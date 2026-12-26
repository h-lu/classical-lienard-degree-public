module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.Envelope

@[expose] public section

/-! Finite physical returns in a radial strip. -/

noncomputable section
namespace SparseLienard
open Set Filter Metric Hilbert16Target Polynomial
open scoped Topology NNReal ContDiff

private theorem bounded_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (V : E → E) {K L : ℝ≥0} (lip : LipschitzWith K V)
    (bound : ∀ x, ‖V x‖ ≤ L) (z : E) {T : ℝ} (hT : 0 ≤ T) :
    ∃ γ, γ 0 = z ∧ ∀ t ∈ Icc 0 T, HasDerivAt γ (V (γ t)) t := by
  let t₀ : Icc (-1:ℝ) (T+1) := ⟨0,by constructor <;> linarith⟩
  have pl : IsPicardLindelof (fun _ p => V p) t₀ z
      ⟨L*(T+1),mul_nonneg L.coe_nonneg (by linarith)⟩ 0 L K := by
    refine ⟨fun _ _ => lip.lipschitzOnWith,fun _ _ => continuousOn_const,fun _ _ x _ => bound x,?_⟩
    change (L:ℝ)*max (T+1-0) (0-(-1)) ≤ L*(T+1)-0
    rw [max_eq_left (by linarith)]
    simp
  obtain ⟨γ,init,ode⟩ := pl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨γ,init,fun t ht => ?_⟩
  have hl : -1 < t := by linarith [ht.1]
  have hr : t < T+1 := by linarith [ht.2]
  exact (ode t ⟨hl.le,hr.le⟩).hasDerivAt (Icc_mem_nhds hl hr)

/-- At the first return to zero after positive departure, the incoming
derivative is nonpositive. -/
theorem first_zero_of_positive_departure {f : ℝ → ℝ} {T d : ℝ} (fc : ContinuousOn f (Icc 0 T))
    (f0 : f 0 = 0) (dep : HasDerivAt f d 0) (dpos : 0 < d)
    (cross : ∃ t ∈ Ioc 0 T, f t ≤ 0) :
    ∃ t ∈ Ioc 0 T, f t = 0 ∧ (∀ s ∈ Ioo 0 t, 0 < f s) ∧ deriv f t ≤ 0 := by
  obtain ⟨u,hu,fu⟩ := cross
  have posSlope : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < slope f 0 s :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp dep).2 (Ioi_mem_nhds dpos)
  have near : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < f s := by
    filter_upwards [posSlope,self_mem_nhdsWithin] with s ds hs
    change 0 < s at hs
    simpa [slope_def_field,f0,div_pos_iff_of_pos_right hs] using ds
  obtain ⟨a,ha,good⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp near
  have au : a < u := lt_of_not_ge (fun le => fu.not_gt (good ⟨hu.1,le⟩))
  have fa : 0 < f a := good ⟨ha,le_rfl⟩
  let C := Icc a u ∩ f ⁻¹' Iic 0
  have compact : IsCompact C := isCompact_Icc.of_isClosed_subset
    ((fc.mono (Icc_subset_Icc ha.le hu.2)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
    inter_subset_left
  obtain ⟨t,⟨ht,ft⟩,least⟩ := compact.exists_isLeast ⟨u,⟨au.le,le_rfl⟩,fu⟩
  have at' : a < t := ht.1.lt_of_ne (fun e => fa.not_ge (e ▸ ft))
  have inside (s : ℝ) (hs : s ∈ Ioo 0 t) : 0 < f s := by
    rcases le_or_gt s a with h|h
    · exact good ⟨hs.1,h⟩
    · exact lt_of_not_ge (fun nonpos => (least ⟨⟨h.le,hs.2.le.trans ht.2⟩,nonpos⟩).not_gt hs.2)
  obtain ⟨v,hv,fv⟩ := intermediate_value_Icc' ht.1
    (fc.mono (Icc_subset_Icc ha.le (ht.2.trans hu.2))) ⟨ft,fa.le⟩
  have vt : v = t := le_antisymm hv.2 (least ⟨⟨hv.1,hv.2.trans ht.2⟩,fv.le⟩)
  subst v
  refine ⟨t,⟨ha.trans at',ht.2.trans hu.2⟩,fv,inside,?_⟩
  by_contra! positive
  have du := (differentiableAt_of_deriv_ne_zero positive.ne').hasDerivAt
  have sl : ∀ᶠ s in 𝓝[<] t, 0 < slope f t s :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp du).1 (Ioi_mem_nhds positive)
  have window : ∀ᶠ s in 𝓝[<] t, s ∈ Ioo 0 t := Ioo_mem_nhdsLT (lt_trans ha at')
  obtain ⟨s,hs,ds⟩ := (window.and sl).exists
  have below := inside s hs
  change 0 < slope f t s at ds
  rw [slope_def_field,fv,sub_zero,div_pos_iff] at ds
  rcases ds with p|p
  · linarith [hs.2,p.2]
  · linarith [p.1]

private theorem angular_drift {ε K r y p : ℝ} (k : 0 ≤ K)
    (hr : 0 < r) (bound : |p| ≤ K*r^2) :
    ((-ε*r)*r-y*(y-p))/(r^2+y^2) - K*r + min ε 1 ≤ 0 := by
  have den : 0 < r^2+y^2 := by positivity
  have yr : |y| *r ≤ r^2+y^2 := by nlinarith [sq_nonneg (|y|-r),sq_abs y,sq_nonneg y,sq_nonneg r]
  have damp : min ε 1 * (r^2+y^2) ≤ ε*r^2+y^2 := by
    nlinarith [mul_le_mul_of_nonneg_right (min_le_left ε 1) (sq_nonneg r),
      mul_le_mul_of_nonneg_right (min_le_right ε 1) (sq_nonneg y)]
  have force : y*p ≤ K*r*(r^2+y^2) := calc
    _ ≤ |y| *|p| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ |y| *(K*r^2) := mul_le_mul_of_nonneg_left bound (abs_nonneg _)
    _ = K*r*(|y| *r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left yr (mul_nonneg k hr.le)
  have := (div_le_iff₀ den).mpr (show (-ε*r)*r-y*(y-p) ≤ (K*r-min ε 1)*(r^2+y^2) by
    linarith only [force,damp])
  linarith

/-- A positive radial arc with quadratic damping at zero cannot stay in
a bounded radial strip indefinitely. The estimate uses the physical clock. -/
theorem radial_residence_bound {r y q : ℝ → ℝ} {ε K m h T : ℝ}
    (he : 0 < ε) (k : 0 ≤ K) (hm : m ≤ h) (time : 1 ≤ T)
    (r0 : r 0 = 0) (y0 : y 0 = h) (side : ∀ t ∈ Ioc 0 T, 0 < r t)
    (floorBound : ∀ t ∈ Icc 0 T, m ≤ q (r t))
    (quad : ∀ t ∈ Icc 0 T, |q (r t)| ≤ K*(r t)^2)
    (dr : ∀ t ∈ Icc 0 T, HasDerivAt r (y t - q (r t)) t)
    (dy : ∀ t ∈ Icc 0 T, HasDerivAt y (-ε*r t) t) :
    min ε 1 * (T-1) ≤ Real.pi + (K/ε)*(2*(h-m)) := by
  let I := Icc 0 T
  let E := fun t => (y t-m)^2+ε*(r t)^2
  have zeroI : (0:ℝ) ∈ I := ⟨le_rfl,by linarith⟩
  have energy (t : ℝ) (ht : t ∈ I) :
      HasDerivAt E (2*ε*r t*(m-q (r t))) t := by
    convert! (((dy t ht).sub_const m).pow 2).add (((dr t ht).pow 2).const_mul ε) using 1
    ring
  have decrease : AntitoneOn E I := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun t ht => (energy t ht).continuousAt.continuousWithinAt)
      (f' := fun t => 2*ε*r t*(m-q (r t)))
    · intro t ht; exact (energy t (interior_subset ht)).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (by positivity) (side t ⟨ht.1,ht.2.le⟩).le)
        (sub_nonpos.mpr (floorBound t ⟨ht.1.le,ht.2.le⟩))
  have height t (ht : t ∈ I) : 2*m-h ≤ y t ∧ y t ≤ h := by
    have b := decrease zeroI ht ht.1
    dsimp [E] at b
    rw [r0,y0] at b
    have absBound : |y t-m| ≤ h-m := (sq_le_sq₀ (abs_nonneg _) (sub_nonneg.mpr hm)).mp (by
      rw [sq_abs]; nlinarith [mul_nonneg he.le (sq_nonneg (r t))])
    obtain ⟨l,u⟩ := abs_le.mp absBound
    constructor <;> linarith
  let c := min ε 1
  let Z := fun t => Real.arctan (y t/r t)+(K/ε)*y t+c*t
  let J := Icc 1 T
  have inI (t : ℝ) (ht : t ∈ J) : t ∈ I := ⟨by linarith [ht.1],ht.2⟩
  have pos (t : ℝ) (ht : t ∈ J) : 0 < r t := side t ⟨by linarith [ht.1],ht.2⟩
  let d := fun t => ((-ε*r t)*r t-y t*(y t-q (r t)))/((r t)^2+(y t)^2)-K*r t+c
  have derivZ t (ht : t ∈ J) : HasDerivAt Z (d t) t := by
    have h := pos t ht
    have den : (r t)^2+(y t)^2 ≠ 0 := by positivity
    convert! ((((dy t (inI t ht)).div (dr t (inI t ht)) h.ne').arctan).add
      ((dy t (inI t ht)).const_mul (K/ε))).add ((hasDerivAt_id t).const_mul c) using 1
    dsimp [d]
    field_simp
    ring
  have fall : AntitoneOn Z J := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun t ht => (derivZ t ht).continuousAt.continuousWithinAt) (f' := d)
    · intro t ht; exact (derivZ t (interior_subset ht)).hasDerivWithinAt
    · intro t ht
      exact angular_drift k (pos t (interior_subset ht)) (quad t (inI t (interior_subset ht)))
  have zFall := fall (left_mem_Icc.mpr time) (right_mem_Icc.mpr time) time
  have bound := mul_le_mul_of_nonneg_left (show y 1-y T ≤ 2*(h-m) by
    linarith [(height 1 ⟨by norm_num,time⟩).2,(height T ⟨by linarith,le_rfl⟩).1]) (div_nonneg k he.le)
  dsimp [Z,c] at zFall
  linarith [Real.arctan_lt_pi_div_two (y 1/r 1),Real.neg_pi_div_two_lt_arctan (y T/r T)]

/-- Solve a plane field after projecting its inputs to a fixed compact rectangle. -/
private theorem curve_on_rectangle (F : ℝ × ℝ → ℝ × ℝ) (sm : ContDiff ℝ 1 F)
    {R l h T : ℝ} (hR : 0 ≤ R) (lh : l ≤ h) (hT : 0 ≤ T) :
    let clip := fun z : ℝ × ℝ => (max 0 (min R z.1),max l (min h z.2))
    ∃ γ : ℝ → ℝ × ℝ, γ 0 = (0,h) ∧ ∀ t ∈ Icc 0 T, HasDerivAt γ (F (clip (γ t))) t := by
  let clip := fun z : ℝ × ℝ => (max 0 (min R z.1),max l (min h z.2))
  let rect := Icc (0:ℝ) R ×ˢ Icc l h
  have mem (z : ℝ × ℝ) : clip z ∈ rect :=
    ⟨⟨le_max_left _ _,max_le hR (min_le_left _ _)⟩,le_max_left _ _,max_le lh (min_le_left _ _)⟩
  have cp : IsCompact rect := isCompact_Icc.prod isCompact_Icc
  obtain ⟨K,k⟩ := sm.contDiffOn.exists_lipschitzOnWith (s := rect) one_ne_zero
    ((convex_Icc _ _).prod (convex_Icc _ _)) cp
  have rcLip := (LipschitzWith.prod_fst (α := ℝ) (β := ℝ)).const_min R |>.const_max 0
  have ycLip := (LipschitzWith.prod_snd (α := ℝ) (β := ℝ)).const_min h |>.const_max l
  have lip : LipschitzWith 1 clip := by simpa only [max_self] using rcLip.prodMk ycLip
  have lv : LipschitzWith K (F ∘ clip) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact (k.dist_le_mul _ (mem x) _ (mem y)).trans (mul_le_mul_of_nonneg_left
      (by simpa only [NNReal.coe_one,one_mul] using lip.dist_le_mul x y) K.coe_nonneg)
  obtain ⟨M,bound⟩ := cp.exists_bound_of_continuousOn sm.continuous.continuousOn
  exact bounded_curve (F ∘ clip) lv (L := ⟨max 0 M,le_max_left _ _⟩)
    (fun z => (bound _ (mem z)).trans (le_max_right _ _)) (0,h) hT

private theorem clipped_radial_curve {q : ℝ → ℝ} (smooth : ContDiff ℝ 1 q)
    {ε R h T : ℝ} (he : 0 < ε) (hR : 0 < R) (hT : 0 ≤ T) (barrier : h < q R) :
    let clip := fun x => max 0 (min R x)
    ∃ r y : ℝ → ℝ, r 0 = 0 ∧ y 0 = h ∧
      ∀ t ∈ Icc 0 T, r t ≤ R ∧ HasDerivAt r (y t-q (clip (r t))) t ∧
        HasDerivAt y (-ε*clip (r t)) t := by
  let clip := fun x => max 0 (min R x)
  let low := h-ε*R*T
  let yc := fun u => max low (min h u)
  let F := fun z : ℝ × ℝ => (z.2-q z.1,-ε*z.1)
  have lh : low ≤ h := sub_le_self _ (mul_nonneg (mul_nonneg he.le hR.le) hT)
  have rmem (x : ℝ) : clip x ∈ Icc 0 R := ⟨le_max_left _ _,max_le hR.le (min_le_left _ _)⟩
  have cs : ContDiff ℝ 1 F := (contDiff_snd.sub (smooth.comp contDiff_fst)).prodMk
    (contDiff_const.mul contDiff_fst)
  obtain ⟨γ,init,ode⟩ := curve_on_rectangle F cs hR.le lh hT
  let r := fun t => (γ t).1
  let y := fun t => (γ t).2
  let I := Icc 0 T
  have r0 : r 0 = 0 := congrArg Prod.fst init
  have y0 : y 0 = h := congrArg Prod.snd init
  have rawR t (ht : t ∈ I) : HasDerivAt r (yc (y t)-q (clip (r t))) t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (ode t ht)
  have rawY t (ht : t ∈ I) : HasDerivAt y (-ε*clip (r t)) t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (ode t ht)
  have zeroI : (0:ℝ) ∈ I := ⟨le_rfl,hT⟩
  have down : AntitoneOn y I := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun t ht => (rawY t ht).continuousAt.continuousWithinAt) (f' := fun t => -ε*clip (r t))
    · intro t ht; exact (rawY t (interior_subset ht)).hasDerivWithinAt
    · intro t _; exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he.le) (rmem _).1
  have up : MonotoneOn (fun t => y t+ε*R*t) I := by
    have d t (ht : t ∈ I) := (rawY t ht).add ((hasDerivAt_id t).const_mul (ε*R))
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t ht => (d t ht).continuousAt.continuousWithinAt) (f' := fun t => -ε*clip (r t)+ε*R)
    · intro t ht; simpa using (d t (interior_subset ht)).hasDerivWithinAt
    · intro t _; nlinarith [mul_le_mul_of_nonneg_left (rmem (r t)).2 he.le]
  have yh t (ht : t ∈ I) : y t ≤ h := y0 ▸ down zeroI ht ht.1
  have dr t (ht : t ∈ I) : HasDerivAt r (y t-q (clip (r t))) t := by
    have le := up zeroI ht ht.1
    simp only [y0,mul_zero,add_zero] at le
    have lower : low ≤ y t := by
      dsimp [low]; linarith [mul_le_mul_of_nonneg_left ht.2 (mul_nonneg he.le hR.le)]
    simpa only [yc,min_eq_right (yh t ht),max_eq_right lower] using rawR t ht
  refine ⟨r,y,r0,y0,fun t ht => ⟨?_,dr t ht,rawY t ht⟩⟩
  by_contra! beyond
  have cont : ContinuousOn (fun t => -r t) (Icc 0 t) := fun s hs =>
    (dr s ⟨hs.1,hs.2.trans ht.2⟩).neg.continuousAt.continuousWithinAt
  obtain ⟨s,hs,eq,ds⟩ := descending_crossing (c := -R) ht.1 cont (by simpa [r0] using hR) (by simpa using beyond)
  have rs : r s = R := neg_injective eq
  have inside : s ∈ I := ⟨hs.1.le,hs.2.le.trans ht.2⟩
  change deriv (-r) s ≤ 0 at ds
  rw [(dr s inside).neg.deriv] at ds
  simp [clip,rs,hR.le] at ds
  linarith [yh s inside]

/-- A barrier at one finite radius and a quadratic bound at zero
suffice for a transverse half-return in physical time. -/
theorem finite_radial_return {q : ℝ → ℝ} (smooth : ContDiff ℝ 1 q) (zero : q 0 = 0)
    {ε R h K : ℝ} (he : 0 < ε) (hR : 0 < R) (hh : 0 < h) (barrier : h < q R)
    (k : 0 ≤ K) (quad : ∀ x ∈ Icc 0 R, |q x| ≤ K*x^2) :
    ∃ (T : ℝ) (r y : ℝ → ℝ), 0 < T ∧ r 0 = 0 ∧ y 0 = h ∧ r T = 0 ∧ y T < 0 ∧
      (∀ t ∈ Ioo 0 T, 0 < r t) ∧ ∀ t ∈ Icc 0 T,
        r t ≤ R ∧ HasDerivAt r (y t-q (r t)) t ∧ HasDerivAt y (-ε*r t) t := by
  let m := -(K*R^2)
  let c := min ε 1
  let delay := Real.pi+(K/ε)*(2*(h-m))
  let T := 2+delay/c
  have hm : m ≤ h := (neg_nonpos.mpr (mul_nonneg k (sq_nonneg R))).trans hh.le
  have cpos : 0 < c := lt_min he zero_lt_one
  have dpos : 0 ≤ delay := add_nonneg Real.pi_pos.le
    (mul_nonneg (div_nonneg k he.le) (by linarith))
  have long : 1 ≤ T := by dsimp [T]; linarith [div_nonneg dpos cpos.le]
  have expired : delay < c*(T-1) := by dsimp [T]; field_simp; nlinarith
  obtain ⟨r,y,r0,y0,raw⟩ := clipped_radial_curve smooth he hR (zero_le_one.trans long) barrier
  let I := Icc 0 T
  have rc : ContinuousOn r I := fun t ht => (raw t ht).2.1.continuousAt.continuousWithinAt
  have dynamics (t : ℝ) (ht : t ∈ I) (pos : 0 ≤ r t) :
      HasDerivAt r (y t-q (r t)) t ∧ HasDerivAt y (-ε*r t) t := by
    simpa only [min_eq_right (raw t ht).1,max_eq_right pos] using (raw t ht).2
  have cross : ∃ t ∈ Ioc 0 T, r t ≤ 0 := by
    by_contra! no
    have nonneg t (ht : t ∈ I) : 0 ≤ r t := by
      rcases ht.1.eq_or_lt with e|gt
      · rw [← e,r0]
      · exact (no t ⟨gt,ht.2⟩).le
    have qbound t (ht : t ∈ I) := quad (r t) ⟨nonneg t ht,(raw t ht).1⟩
    have floorBound t (ht : t ∈ I) : m ≤ q (r t) := by
      have sq := pow_le_pow_left₀ (nonneg t ht) (raw t ht).1 2
      dsimp [m]
      linarith [(abs_le.mp (qbound t ht)).1,mul_le_mul_of_nonneg_left sq k]
    exact expired.not_ge (radial_residence_bound he k hm long r0 y0 no floorBound qbound
      (fun t ht => (dynamics t ht (nonneg t ht)).1) (fun t ht => (dynamics t ht (nonneg t ht)).2))
  have init := (dynamics 0 ⟨le_rfl,zero_le_one.trans long⟩ r0.ge).1
  rw [r0,y0,zero,sub_zero] at init
  obtain ⟨t,ht,rt,side,arr⟩ := first_zero_of_positive_departure rc r0 init hh cross
  have ok s (hs : s ∈ Icc 0 t) : 0 ≤ r s := by
    rcases hs.1.eq_or_lt with e|gt
    · rw [← e,r0]
    rcases hs.2.eq_or_lt with e|lt
    · rw [e,rt]
    exact (side s ⟨gt,lt⟩).le
  have ode s (hs : s ∈ Icc 0 t) := dynamics s ⟨hs.1,hs.2.trans ht.2⟩ (ok s hs)
  have last := (ode t ⟨ht.1.le,le_rfl⟩).1.deriv
  rw [rt,zero,sub_zero] at last
  have nonzero : y t ≠ 0 := by
    intro eq
    let F := fun z : ℝ × ℝ => (z.2-q z.1,-ε*z.1)
    have sm : ContDiff ℝ 1 F := (contDiff_snd.sub (smooth.comp contDiff_fst)).prodMk
      (contDiff_const.mul contDiff_fst)
    let γ := fun s => (r s,y s)
    have dγ s (hs : s ∈ Icc 0 t) : HasDerivAt γ (F (γ s)) s := (ode s hs).1.prodMk (ode s hs).2
    have d₀ s : HasDerivAt (fun _ : ℝ => ((0,0):ℝ×ℝ)) (F (0,0)) s := by
      rw [show F (0,0) = 0 by ext <;> simp [F,zero]]
      exact hasDerivAt_const s ((0,0):ℝ×ℝ)
    have uniq := Hilbert16.continuousEndpointUniqueness univ F isOpen_univ sm.contDiffOn
      (Icc 0 t) ordConnected_Icc t ⟨ht.1.le,le_rfl⟩ γ (fun _ => (0,0))
      (fun s hs => (dγ s hs).continuousAt.continuousWithinAt) continuousOn_const
      (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
      (fun s hs => dγ s (interior_subset hs)) (fun s _ => d₀ s)
      (by dsimp [γ]; rw [rt,eq])
    have bad := congrArg Prod.snd (uniq (show (0:ℝ) ∈ Icc 0 t from ⟨le_rfl,ht.1.le⟩))
    exact hh.ne' (y0 ▸ bad)
  exact ⟨t,r,y,ht.1,r0,y0,rt,(last ▸ arr).lt_of_ne nonzero,side,
    fun s hs => ⟨(raw s ⟨hs.1,hs.2.trans ht.2⟩).1,ode s hs⟩⟩

/-- Physical existence for the literal signed Liénard vector field. -/
theorem halfFlight_of_radius_barrier {P : ℝ[X]} (vanish : X^2 ∣ P) {ε σ h R : ℝ}
    (he : 0 < ε) (unit : σ*σ = 1) (hh : 0 < h) (hR : 0 < R) (barrier : h < P.eval (σ*R)) :
    ∃ b, Nonempty (HalfFlight (field P ε) σ h b) := by
  obtain ⟨Q,eqP⟩ := vanish
  let q := fun r => P.eval (σ*r)
  have sm : ContDiff ℝ 1 q := by
    have hp : ContDiff ℝ 1 P.eval := by simpa using (Polynomial.contDiff_aeval (𝕜 := ℝ) P 1)
    exact hp.comp (contDiff_const.mul contDiff_id)
  have z : q 0 = 0 := by simp [q,eqP]
  obtain ⟨M,bound⟩ := (isCompact_Icc (a := 0) (b := R)).exists_bound_of_continuousOn
    (Q.continuous.comp (continuous_const.mul continuous_id) :
      Continuous (fun r : ℝ => Q.eval (σ*r))).continuousOn
  let K := max 0 M
  have quad (x : ℝ) (hx : x ∈ Icc 0 R) : |q x| ≤ K*x^2 := by
    have val : q x = x^2*Q.eval (σ*x) := by
      simp only [q,eqP,eval_mul,eval_pow,eval_X,mul_pow,pow_two σ,unit,one_mul]
    rw [val,abs_mul,abs_of_nonneg (sq_nonneg x),mul_comm K]
    exact mul_le_mul_of_nonneg_left ((bound x hx).trans (le_max_right _ _)) (sq_nonneg x)
  obtain ⟨T,r,y,tpos,r0,y0,rt,yt,side,ode⟩ :=
    finite_radial_return sm z he hR hh barrier (le_max_left 0 M) quad
  refine ⟨y T,⟨⟨T,fun t => ![σ*r t,y t],tpos,hh,yt,?_,?_,?_,?_⟩⟩⟩
  · ext i; fin_cases i <;> simp [axis,r0,y0]
  · ext i; fin_cases i <;> simp [axis,rt]
  · intro t ht
    apply hasDerivWithinAt_pi.mpr
    intro i
    fin_cases i
    · simpa [q] using ((ode t ht).2.1.const_mul σ).hasDerivWithinAt (s := Icc 0 T)
    · convert! (ode t ht).2.2.hasDerivWithinAt (s := Icc 0 T) using 1
      simp
      linear_combination ε*r t*unit
  · intro t ht
    change 0 < σ*(σ*r t)
    simpa only [← mul_assoc,unit,one_mul] using side t ht

/-- Coercivity of the reflected primitive supplies a radius barrier for
every positive launch, independently of the size of its coefficients. -/
theorem halfFlight_of_coercive {P : ℝ[X]} {ε σ h : ℝ} (divisible : X^2 ∣ P)
    (he : 0 < ε) (unit : σ*σ=1) (hh : 0 < h)
    (coercive : Tendsto (fun x => P.eval (σ*x)) atTop atTop) :
    ∃ b, Nonempty (HalfFlight (field P ε) σ h b) := by
  obtain ⟨R,pos,barrier⟩ := ((eventually_gt_atTop (0:ℝ)).and (coercive.eventually_gt_atTop h)).exists
  exact halfFlight_of_radius_barrier divisible he unit hh pos barrier

/-- Reflection of a right-forward flight in an even classical primitive
produces its left-backward counterpart with the same two ordinates. -/
def HalfFlight.reflect_even {P : ℝ[X]} {ε h b : ℝ} (H : HalfFlight (field P ε) 1 h b)
    (even : ∀ x, P.eval (-x)=P.eval x) : HalfFlight (field P ε) (-1) h b := by
  refine ⟨H.time,(fun t => ![-H.path t 0,H.path t 1]),H.time_pos,H.upper_pos,H.lower_neg,?_,?_,?_,?_⟩
  · ext i; fin_cases i <;> simp [H.start,axis]
  · ext i; fin_cases i <;> simp [H.finish,axis]
  · intro t ht
    have ode := H.solves t ht
    apply hasDerivWithinAt_pi.mpr
    intro i; fin_cases i
    · convert! (hasDerivWithinAt_pi.mp ode 0).neg using 1; simp [even]
    · convert! hasDerivWithinAt_pi.mp ode 1 using 1; simp
  · intro t ht; simpa using H.side t ht

end SparseLienard
