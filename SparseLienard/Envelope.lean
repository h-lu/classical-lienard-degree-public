module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.HalfReturn

public section

/-! Finite inward envelope in physical time. Subtract a constant floor
from the ordinate in the oscillator energy before differentiating. -/

noncomputable section
namespace SparseLienard
open Set Filter Hilbert16Target
open scoped Topology

/-- One-sided bound for a half-flight above a primitive floor. The
horizontal coordinate can be either the physical x or its reflection. -/
theorem lower_hit_barrier {ε σ h b m R : ℝ} {F : Polynomial ℝ}
    (H : HalfFlight (field F ε) σ h b) (hε : 0 ≤ ε) (hR : 0 ≤ R)
    (hm : m ≤ h) (radius : ∀ t ∈ Icc 0 H.time, |H.path t 0| ≤ R)
    (floorBound : ∀ t ∈ Icc 0 H.time, m ≤ F.eval (H.path t 0)) :
    m - Real.sqrt ε * R ≤ b := by
  let x := fun t => H.path t 0
  let y := fun t => H.path t 1
  let E := fun t => (y t-m)^2 + ε*(x t)^2
  have y0 : y 0 = h := congrFun H.start 1
  have xe : x H.time = 0 := congrFun H.finish 0
  have ye : y H.time = b := congrFun H.finish 1
  have xc : ContinuousOn x (Icc 0 H.time) :=
    (continuous_apply 0).comp_continuousOn H.solves.continuousOn
  have yc : ContinuousOn y (Icc 0 H.time) :=
    (continuous_apply 1).comp_continuousOn H.solves.continuousOn
  have Ec : ContinuousOn E (Icc 0 H.time) :=
    ((yc.sub continuousOn_const).pow 2).add (continuousOn_const.mul (xc.pow 2))
  let dE := fun t => 2*ε*(σ*x t)*(m-F.eval (x t))
  have mono : AntitoneOn E (Icc 0 H.time) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) Ec (f' := dE)
    · intro t ht
      rw [interior_Icc] at ht
      have d := (H.solves t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      have dx := hasDerivAt_pi.mp d 0
      have dy := hasDerivAt_pi.mp d 1
      have dx' : HasDerivAt x (σ * (y t - F.eval (x t))) t := by simpa [x,y] using dx
      have dy' : HasDerivAt y (σ * (-ε * x t)) t := by simpa [x,y] using dy
      convert! (((dy'.sub_const m).pow 2).add ((dx'.pow 2).const_mul ε)).hasDerivWithinAt using 1
      dsimp [dE]
      ring
    · intro t ht
      rw [interior_Icc] at ht
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (mul_nonneg (by norm_num) hε) (H.side t ht).le)
        (sub_nonpos.mpr (floorBound t ⟨ht.1.le,ht.2.le⟩))
  by_cases mb : m ≤ b
  · linarith [mul_nonneg (Real.sqrt_nonneg ε) hR]
  obtain ⟨t,ht,yt⟩ := intermediate_value_Icc' H.time_pos.le yc
    (show m ∈ Icc (y H.time) (y 0) by rw [ye,y0]; exact ⟨le_of_not_ge mb,hm⟩)
  have bound := mono ht ⟨H.time_pos.le,le_rfl⟩ ht.2
  simp [E,yt,ye,xe] at bound
  have xr : (x t)^2 ≤ R^2 := by
    have := pow_le_pow_left₀ (abs_nonneg (x t)) (radius t ht) 2
    simpa only [sq_abs] using this
  have sq : (b-m)^2 ≤ (Real.sqrt ε * R)^2 := by
    rw [mul_pow,Real.sq_sqrt hε]
    exact bound.trans (mul_le_mul_of_nonneg_left xr hε)
  nlinarith [mul_nonneg (Real.sqrt_nonneg ε) hR, sq_nonneg ((b-m)+(Real.sqrt ε*R))]

/-- A differentiable path crossing a level downward has a crossing with
nonpositive derivative, even when it meets the level repeatedly. -/
theorem descending_crossing {f : ℝ → ℝ} {u v c : ℝ} (uv : u ≤ v)
    (cont : ContinuousOn f (Icc u v)) (hu : c < f u) (hv : f v < c) :
    ∃ t ∈ Ioo u v, f t = c ∧ deriv f t ≤ 0 := by
  classical
  let K := Icc u v ∩ f ⁻¹' {c}
  obtain ⟨z,hz,ez⟩ := intermediate_value_Icc' uv cont ⟨hv.le,hu.le⟩
  have hcompact : IsCompact K :=
    isCompact_Icc.of_isClosed_subset (cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
      inter_subset_left
  obtain ⟨t,ht,last⟩ := hcompact.exists_isGreatest ⟨z,hz,ez⟩
  obtain ⟨htuv,ft⟩ := ht
  change f t = c at ft
  have ut : u < t := lt_of_le_of_ne htuv.1 (fun e => hu.ne (by rw [e]; exact ft.symm))
  have tv : t < v := lt_of_le_of_ne htuv.2 (fun e => hv.ne (e ▸ ft))
  refine ⟨t,⟨ut,tv⟩,ft,?_⟩
  by_contra! pos
  have df := (differentiableAt_of_deriv_ne_zero pos.ne').hasDerivAt
  have right := (hasDerivAt_iff_tendsto_slope_left_right.mp df).2 (Ioi_mem_nhds pos)
  have window : ∀ᶠ s in 𝓝[>] t, s ∈ Ioo t v := Ioo_mem_nhdsGT tv
  have rising : ∀ᶠ s in 𝓝[>] t, 0 < slope f t s := right
  obtain ⟨s,hs,hsl⟩ := (window.and rising).exists
  change 0 < slope f t s at hsl
  rw [slope_def_field, div_pos_iff_of_pos_right (sub_pos.mpr hs.1), sub_pos, ft] at hsl
  obtain ⟨q,hq,fq⟩ := intermediate_value_Icc' hs.2.le
    (cont.mono (Icc_subset_Icc_left (ut.trans hs.1).le)) ⟨hv.le,hsl.le⟩
  exact (last ⟨⟨(ut.trans hs.1).le.trans hq.1, hq.2⟩,fq⟩).not_gt (hs.1.trans_le hq.1)

/-- A lower hit is below any value of the radial profile at a positive
radius passed by the orbit. This uses the last downward crossing. -/
theorem lower_hit_le_passed_value {F : Polynomial ℝ} {ε σ h b ρ : ℝ}
    (H : HalfFlight (field F ε) σ h b) (hε : 0 ≤ ε) (unit : σ*σ = 1) (hρ : 0 < ρ)
    (passage : ∃ t ∈ Icc 0 H.time, ρ < σ * H.path t 0) : b ≤ F.eval (σ*ρ) := by
  let r := fun t => σ * H.path t 0
  let y := fun t => H.path t 1
  let I := Icc 0 H.time
  have rc : ContinuousOn r I := continuousOn_const.mul
    ((continuous_apply 0).comp_continuousOn H.solves.continuousOn)
  have yc : ContinuousOn y I := (continuous_apply 1).comp_continuousOn H.solves.continuousOn
  have d t (ht : t ∈ Ioo 0 H.time) := (H.solves t ⟨ht.1.le,ht.2.le⟩).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)
  have mono : AntitoneOn y I := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) yc (f' := fun t => -ε*r t)
    · intro t ht
      rw [interior_Icc] at ht
      have dy := (hasDerivAt_pi.mp (d t ht) 1).hasDerivWithinAt (s := interior I)
      convert! dy using 1
      simp [r]
      ring
    · intro t ht
      rw [interior_Icc] at ht
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε) (H.side t ht).le
  obtain ⟨s,hs,rad⟩ := passage
  have re : r H.time = 0 := by simp [r,H.finish]
  obtain ⟨t,ht,rt,dt⟩ := descending_crossing hs.2 (rc.mono (Icc_subset_Icc_left hs.1))
    rad (re ▸ hρ)
  have inside : t ∈ Ioo 0 H.time := ⟨hs.1.trans_lt ht.1,ht.2⟩
  have dr : HasDerivAt r (y t - F.eval (H.path t 0)) t := by
    have dx := (hasDerivAt_pi.mp (d t inside) 0).const_mul σ
    simpa [r,y,← mul_assoc,unit] using dx
  have xx : H.path t 0 = σ*ρ := by rw [← rt]; simp [r,← mul_assoc,unit]
  rw [dr.deriv,xx] at dt
  have le := mono ⟨inside.1.le,inside.2.le⟩ ⟨H.time_pos.le,le_rfl⟩ inside.2.le
  exact (show b ≤ y t by simpa [y,H.finish] using le).trans (sub_nonpos.mp dt)

set_option maxHeartbeats 1200000 in
/-- Reversing the clock and the ordinate exchanges upper and lower
envelopes and changes the sign of the entire primitive. -/
theorem HalfFlight.exists_flip_coordinates {P : Polynomial ℝ} {ε σ h b : ℝ}
    (H : HalfFlight (field P ε) σ h b) :
    ∃ G : HalfFlight (field (-P) ε) σ (-b) (-h),
      G.time = H.time ∧ (∀ t, G.path t 0 = H.path (H.time-t) 0) ∧
      ∀ t, G.path t 1 = -H.path (H.time-t) 1 := by
  let rev := fun t => ![H.path (H.time-t) 0, -H.path (H.time-t) 1]
  have dRev : IsIntegralCurveOn rev (fun _ z => σ • fieldValue (field (-P) ε) z)
      (Icc 0 H.time) := by
    intro t ht
    have back (s : ℝ) (hs : s ∈ Icc 0 H.time) : H.time-s ∈ Icc 0 H.time :=
      ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩
    have d := (H.solves _ (back t ht)).scomp t
      ((hasDerivAt_id t).const_sub H.time).hasDerivWithinAt back
    apply hasDerivWithinAt_pi.mpr
    intro i
    fin_cases i
    · convert! (hasDerivWithinAt_pi.mp d 0) using 1
      simp [rev]
      ring
    · convert! (hasDerivWithinAt_pi.mp d 1).neg using 1
      simp [rev]
  exact ⟨{
    time := H.time
    time_pos := H.time_pos
    upper_pos := neg_pos.mpr H.lower_neg
    lower_neg := neg_neg_of_pos H.upper_pos
    path := rev
    start := by ext i; fin_cases i <;> simp [rev,H.finish,axis]
    finish := by ext i; fin_cases i <;> simp [rev,H.start,axis]
    side := fun t ht => H.side _ ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
    solves := dRev },rfl,(fun _ => rfl),fun _ => rfl⟩

theorem HalfFlight.exists_flip {P : Polynomial ℝ} {ε σ h b : ℝ}
    (H : HalfFlight (field P ε) σ h b) :
    ∃ G : HalfFlight (field (-P) ε) σ (-b) (-h),
      G.time = H.time ∧ ∀ t, G.path t 0 = H.path (H.time-t) 0 := by
  obtain ⟨G,tm,x,_⟩ := H.exists_flip_coordinates
  exact ⟨G,tm,x⟩

theorem upper_hit_ceiling {P : Polynomial ℝ} {ε σ h b M R : ℝ}
    (H : HalfFlight (field P ε) σ h b) (hε : 0 ≤ ε) (hR : 0 ≤ R)
    (hb : b ≤ M) (radius : ∀ t ∈ Icc 0 H.time, |H.path t 0| ≤ R)
    (ceiling : ∀ t ∈ Icc 0 H.time, P.eval (H.path t 0) ≤ M) :
    h ≤ M + Real.sqrt ε * R := by
  have back (s : ℝ) (hs : s ∈ Icc 0 H.time) : H.time-s ∈ Icc 0 H.time :=
    ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
  obtain ⟨G,tG,xG⟩ := H.exists_flip
  have rad : ∀ s ∈ Icc 0 G.time, |G.path s 0| ≤ R := by
    simpa only [tG,xG] using
      (fun s hs => radius (H.time-s) (back s hs) :
        ∀ s ∈ Icc 0 H.time, |H.path (H.time-s) 0| ≤ R)
  have floorBound : ∀ s ∈ Icc 0 G.time, -M ≤ (-P).eval (G.path s 0) := by
    simp only [tG,xG,Polynomial.eval_neg,neg_le_neg_iff]
    exact fun s hs => ceiling (H.time-s) (back s hs)
  have bound := lower_hit_barrier G hε hR (neg_le_neg hb) rad floorBound
  linarith

theorem passed_value_le_upper_hit {P : Polynomial ℝ} {ε σ h b ρ : ℝ}
    (H : HalfFlight (field P ε) σ h b) (hε : 0 ≤ ε) (unit : σ*σ = 1) (hρ : 0 < ρ)
    (passage : ∃ t ∈ Icc 0 H.time, ρ < σ*H.path t 0) : P.eval (σ*ρ) ≤ h := by
  obtain ⟨t,ht,rt⟩ := passage
  obtain ⟨G,tG,xG⟩ := H.exists_flip
  have visit : ∃ s ∈ Icc 0 G.time, ρ < σ*G.path s 0 := by
    rw [tG]
    refine ⟨H.time-t,⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩,?_⟩
    simpa only [xG,sub_sub_cancel] using rt
  simpa using lower_hit_le_passed_value (F := -P) (ε := ε) (σ := σ) (h := -b) (b := -h) G hε unit hρ visit

end SparseLienard
