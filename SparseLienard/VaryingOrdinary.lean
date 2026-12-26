module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.IncomingIntercept
public import SparseLienard.ProfileComparison

public section

/-! The varying-profile limit at actual physical turns. Growth is required
only as far as each turn. Compact uniform profile convergence suffices. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology

theorem HalfFlight.radius_le_turn {P : ℝ[X]} {ε σ h b T : ℝ}
    (H : HalfFlight (field P ε) σ h b) (he : 0<ε) (unit : σ*σ=1) (zero : P.eval 0=0)
    (tm : T ∈ Ioo 0 H.time) (turn : H.path T 1=P.eval (H.path T 0)) (t : ℝ) (ht : t ∈ Icc 0 H.time) :
    σ*H.path t 0 ≤ σ*H.path T 0 := by
  rcases le_total t T with before|after
  · obtain ⟨x,hx,_⟩ := H.outward_suffix he unit zero tm turn (t := t) ⟨ht.1,before⟩
    exact hx.1.trans hx.2
  · obtain ⟨x,hx,_⟩ := H.inward_suffix he unit zero tm turn (t := t) ⟨after,ht.2⟩
    exact hx.1.trans hx.2

/-- A physical inward leg can be cut below its turn with arbitrarily
small strictly positive vertical gap to the profile. -/
theorem HalfFlight.inward_cut_near_turn {P : ℝ[X]} {ε σ h b η : ℝ}
    (H : HalfFlight (field P ε) σ h b) (he : 0<ε) (unit : σ*σ=1) (zero : P.eval 0=0) (ep : 0<η) :
    ∃ R>0, ∃ g : ℝ → ℝ, InwardGraphOn (fun x => P.eval (σ*x)) ε (Icc 0 R) g ∧
      g 0=b ∧ P.eval (σ*R)-g R<η := by
  obtain ⟨T,tm,tv,sgn⟩ := H.unique_turn zero he
  let r := fun t => σ*H.path t 0
  have dec : StrictAntiOn r (Icc T H.time) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuousOn_const.mul
      ((continuous_apply 0).comp_continuousOn (H.solves.continuousOn.mono (Icc_subset_Icc_left tm.1.le))))
    intro t ht; rw [interior_Icc] at ht
    change deriv (fun s => σ*H.path s 0) t < 0
    rw [(H.radial_velocity unit ⟨tm.1.trans ht.1,ht.2⟩).deriv]
    exact ((sgn t ⟨tm.1.le.trans ht.1.le,ht.2.le⟩).2.1).mpr ht.1
  have cp := H.solves.continuousOn.continuousAt (Icc_mem_nhds tm.1 tm.2)
  have cc := (P.continuous.continuousAt.comp ((continuous_apply 0).continuousAt.comp cp)).sub
    ((continuous_apply 1).continuousAt.comp cp)
  have near : ∀ᶠ t in 𝓝[>] T, P.eval (H.path t 0)-H.path t 1<η :=
    (cc.tendsto.eventually (Iio_mem_nhds (by change P.eval (H.path T 0)-H.path T 1<η; linarith))).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,gap,ht⟩ := (near.and (Ioo_mem_nhdsGT tm.2)).exists
  have tj : t ∈ Icc T H.time := ⟨ht.1.le,ht.2.le⟩
  have rt : 0<r t := H.side t ⟨tm.1.trans ht.1,ht.2⟩
  have cut := dec (left_mem_Icc.mpr tm.2.le) tj ht.1
  obtain ⟨g,G,g0,leg⟩ := H.inward_graph he unit zero tm (sub_eq_zero.mp tv) cut
  exact ⟨r t,rt,g,G,g0,by rw [leg t tj le_rfl]; simpa [r,← mul_assoc,unit] using gap⟩

/-- In a varying family, uniformly bounded profiles on each compact cut
force the radii of actual turns to diverge along high launches. -/
theorem varying_turns_atTop {ι : Type*} {l : Filter ι} {Pn : ι → ℝ[X]} {q : ℝ → ℝ} {ε σ : ℝ}
    {h b T : ι → ℝ} (H : ∀ i, HalfFlight (field (Pn i) ε) σ (h i) (b i))
    (he : 0<ε) (unit : σ*σ=1) (zero : ∀ i, (Pn i).eval 0=0)
    (tm : ∀ i, T i ∈ Ioo 0 (H i).time)
    (turn : ∀ i, (H i).path (T i) 1=(Pn i).eval ((H i).path (T i) 0))
    (qc : ContinuousOn q (Ici 0)) (launch : Tendsto h l atTop)
    (conv : ∀ R≥(0:ℝ), TendstoUniformlyOn (fun i x => (Pn i).eval (σ*x)) q l (Icc 0 R)) :
    Tendsto (fun i => σ*(H i).path (T i) 0) l atTop := by
  apply tendsto_atTop.mpr
  intro a
  let R := max 0 a
  have pos : 0≤R := le_max_left _ _
  obtain ⟨v,_,best⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr pos) (qc.mono Icc_subset_Ici_self)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (conv R pos) 1 zero_lt_one,
    launch.eventually (eventually_gt_atTop (q v+1+ε*R^2+1))] with i near hi
  apply (le_max_right 0 a).trans
  apply ((H i).turn_past_of_launch he unit (zero i) (tm i) (turn i) _ hi).le
  intro x hx
  have err := near x hx
  rw [Real.dist_eq,abs_lt] at err
  have val : q x≤q v := best hx
  linarith [err.1]

/-- Lemma 2.3(ii) for actual high launches with a power barrier ending
at the physical turn. No global tail or return hypothesis on the varying
polynomials is needed beyond the flights appearing in the statement. -/
theorem ordinary_hits_tendsto_of_turn_tails {ι : Type*} {l : Filter ι} {P : ℝ[X]} {Pn : ι → ℝ[X]}
    {ε σ c d K : ℝ} {h b T : ι → ℝ} (H : ∀ i, HalfFlight (field (Pn i) ε) σ (h i) (b i))
    (divisible : X^2 ∣ P) (he : 0<ε) (unit : σ*σ=1) (hc : 0<c) (hd : 2<d)
    (zero : ∀ i, (Pn i).eval 0=0) (tm : ∀ i, T i ∈ Ioo 0 (H i).time)
    (turn : ∀ i, (H i).path (T i) 1=(Pn i).eval ((H i).path (T i) 0))
    (tail : ∀ x≥K, c*x^d ≤ P.eval (σ*x))
    (tails : ∀ᶠ i in l, ∀ x ∈ Icc K (σ*(H i).path (T i) 0), c*x^d ≤ (Pn i).eval (σ*x))
    (launch : Tendsto h l atTop)
    (conv : ∀ R≥(0:ℝ), TendstoUniformlyOn (fun i x => (Pn i).eval (σ*x)) (fun x => P.eval (σ*x)) l (Icc 0 R)) :
    Tendsto b l (𝓝 (ordinaryLimit P ε σ)) := by
  let q := fun x : ℝ => P.eval (σ*x)
  have qc : Continuous q := P.continuous.comp (continuous_const.mul continuous_id)
  have out := varying_turns_atTop H he unit zero tm turn qc.continuousOn launch conv
  let F := polynomialIncomingFamily divisible he unit hc hd tail
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨v,hv⟩ := ((F.intercept_atTop divisible he unit hc hd tail).eventually (Ioi_mem_nhds ha)).exists
    have margin : 0<F.intercept v-a := sub_pos.mpr hv
    let η := (F.intercept v-a)/2
    have ep : 0<η := half_pos margin
    obtain ⟨m,m0,profile⟩ := quadratic_minorant_of_power_tail hc hd.le tail
    let S := max 1 K
    have spos : 0≤S := zero_le_one.trans (le_max_left _ _)
    obtain ⟨R,big,scale⟩ := ((eventually_ge_atTop (1:ℝ)).and
      (eventually_ge_atTop ((v-(m-1)+ε/(2*c))/c))).exists
    have r0 := zero_le_one.trans big
    have sq : R≤R^2 := by nlinarith only [mul_nonneg r0 (sub_nonneg.mpr big)]
    have lift : v ≤ m-1-ε/(2*c)+c*R^2 := by linarith [(div_le_iff₀ hc).mp scale,mul_le_mul_of_nonneg_left sq hc.le]
    filter_upwards [tails,Metric.tendstoUniformlyOn_iff.mp (conv S spos) 1 zero_lt_one,
      Metric.tendstoUniformlyOn_iff.mp (conv R r0) η ep,out.eventually (eventually_gt_atTop R),
      launch.eventually_ge_atTop (m-1-ε/(2*c))] with i taili core near past start
    have barrier := (H i).parabolic_barrier_on_orbit unit hc start (by
      intro t ht
      let r := σ*(H i).path t 0
      have rp : 0<r := (H i).side t ht
      rcases le_total r S with small|large
      · have err := core r ⟨rp.le,small⟩
        rw [Real.dist_eq,abs_lt] at err
        linarith [profile r rp.le,err.2]
      · have powle : r^2 ≤ r^d := by simpa using Real.rpow_le_rpow_of_exponent_le ((le_max_left 1 K).trans large) hd.le
        have tmax := (H i).radius_le_turn he unit (zero i) (tm i) (turn i) t ⟨ht.1.le,ht.2.le⟩
        have powbound := taili r ⟨(le_max_right 1 K).trans large,tmax⟩
        linarith [mul_le_mul_of_nonneg_left powle hc.le])
    obtain ⟨g,G,hit,low⟩ := (H i).inward_graph_with_bound he unit (zero i) (tm i) (turn i) past
      (f := fun x => m-1-ε/(2*c)+c*x^2) barrier
    have Y := F.solves v
    have cmp := ((Y.graph.mono (Icc_subset_Ici_self : Icc 0 R ⊆ Ici 0)).translate (-η)).compare_profiles G he.le (by
      intro x hx; have err := near x hx; rw [Real.dist_eq,abs_lt] at err; linarith [err.2]) (by
      have atR := low R (right_mem_Icc.mpr r0)
      linarith [Y.le_height he.le r0]) 0 (left_mem_Icc.mpr r0)
    rw [hit] at cmp
    change F.intercept v + -η ≤ b i at cmp
    dsimp only [η] at cmp
    linarith only [cmp,margin]
  · intro a ha
    have ord := ordinary_return_limit divisible he unit hc hd.le tail
    obtain ⟨β,lt,pos⟩ := ((ord.2.1.eventually (Iio_mem_nhds ha)).and (eventually_gt_atTop (0:ℝ))).exists
    obtain ⟨H₀⟩ := ord.1 β pos
    let b₀ := lowerHit (field P ε) σ β
    have gap : 0<a-b₀ := sub_pos.mpr lt
    let η := (a-b₀)/4
    have ep : 0<η := by dsimp only [η]; positivity
    have zP : P.eval 0=0 := by obtain ⟨Q,rfl⟩ := divisible; simp
    obtain ⟨R,rp,g,G,hit,atR⟩ := H₀.inward_cut_near_turn he unit zP ep
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (conv R rp.le) η ep,out.eventually (eventually_gt_atTop R)]
      with i near past
    obtain ⟨u,U,finish,_⟩ := (H i).inward_graph he unit (zero i) (tm i) (turn i) past
    have cmp := U.compare_profiles (G.translate (2*η)) he.le (by
      intro x hx
      have err := near x hx
      rw [Real.dist_eq,abs_lt] at err
      linarith [err.1]) (by
      have err := near R (right_mem_Icc.mpr rp.le)
      rw [Real.dist_eq,abs_lt] at err
      linarith [U.below R (right_mem_Icc.mpr rp.le),err.1]) 0 (left_mem_Icc.mpr rp.le)
    rw [finish,hit] at cmp
    change b i≤b₀+2*((a-b₀)/4) at cmp
    linarith

/-- Under a common global power tail, the ordinary limits themselves
converge. Each approximant is the hit of a specific ordinary launch. -/
theorem ordinary_limits_tendsto {P : ℝ[X]} {Pn : ℕ → ℝ[X]} {ε σ c d K : ℝ}
    (divisible : X^2 ∣ P) (divn : ∀ n, X^2 ∣ Pn n) (he : 0<ε) (unit : σ*σ=1)
    (hc : 0<c) (hd : 2<d) (tail : ∀ x≥K, c*x^d ≤ P.eval (σ*x))
    (tails : ∀ n, ∀ x≥K, c*x^d ≤ (Pn n).eval (σ*x))
    (conv : ∀ R≥(0:ℝ), TendstoUniformlyOn (fun n x => (Pn n).eval (σ*x))
      (fun x => P.eval (σ*x)) atTop (Icc 0 R)) :
    Tendsto (fun n => ordinaryLimit (Pn n) ε σ) atTop (𝓝 (ordinaryLimit P ε σ)) := by
  let ℓ := fun n => ordinaryLimit (Pn n) ε σ
  let B := fun n h => lowerHit (field (Pn n) ε) σ h
  have ord (n : ℕ) := ordinary_return_limit (divn n) he unit hc hd.le (tails n)
  have pick (n : ℕ) : ∃ h : ℝ, (n:ℝ)<h ∧ dist (B n h) (ℓ n)<1/((n:ℝ)+1) := by
    exact ((eventually_gt_atTop (n:ℝ)).and
      (Metric.tendsto_nhds.mp (ord n).2.1 _ (by positivity : 0 < 1/((n:ℝ)+1)))).exists
  choose h big err using pick
  let H := fun n => ((ord n).1 (h n) ((Nat.cast_nonneg n).trans_lt (big n))).some
  have z (n : ℕ) : (Pn n).eval 0=0 := by obtain ⟨Q,hQ⟩ := divn n; simp [hQ]
  choose T tm eq _ using fun n => (H n).unique_turn (z n) he
  have launch : Tendsto h atTop atTop := tendsto_atTop_mono (fun n => (big n).le) tendsto_natCast_atTop_atTop
  have hits := ordinary_hits_tendsto_of_turn_tails H divisible he unit hc hd z tm
    (fun n => sub_eq_zero.mp (eq n)) tail (.of_forall fun n x hx => tails n x hx.1) launch conv
  have dif : Tendsto (fun n => B n (h n)-ℓ n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
    · exact fun n => norm_nonneg _
    · exact fun n => by simpa only [Real.norm_eq_abs,← Real.dist_eq] using (err n).le
  simpa only [B,ℓ,sub_sub_cancel,sub_zero] using hits.sub dif

end SparseLienard
