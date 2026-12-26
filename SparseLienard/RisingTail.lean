module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.IncomingEnvelope
public import SparseLienard.ScalarIntervalBounds

public section

/-! A positive slope of the profile in potential coordinates forces small
gaps along the rising part of the radial tail. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology

/-- If the final gap is too small for a rise of slope `c/2` in potential,
the initial gap cannot exceed `2ε/c`. -/
theorem InwardGraphOn.gap_le_on_rising_tail {q q' y : ℝ → ℝ} {ε c a b : ℝ}
    (Y : InwardGraphOn q ε (Icc a b) y) (qc : ContinuousOn q (Icc a b))
    (dq : ∀ x ∈ Ioo a b, HasDerivAt q (q' x) x) (rise : ∀ x ∈ Ioo a b, c*x ≤ q' x)
    (he : 0<ε) (hc : 0<c) (ha : 0 ≤ a) (ab : a ≤ b) (last : q b-y b ≤ c*(b^2-a^2)/4) :
    q a-y a ≤ 2*ε/c := by
  by_contra! large
  let g := fun x => q x-y x
  let v := fun x => q' x-ε*x/g x
  have gc : ContinuousOn g (Icc a b) := qc.sub Y.continuous
  have dg (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt g (v x) x :=
    (dq x hx).sub (Y.equation x (by rwa [interior_Icc]))
  have speed (x : ℝ) (hx : x ∈ Ioo a b) (above : 2*ε/c<g x) : c*x/2 ≤ v x := by
    have gp : 0<g x := (div_pos (by positivity) hc).trans above
    have frac : ε*x/g x ≤ c*x/2 := by
      apply (div_le_iff₀ gp).mpr
      nlinarith only [mul_le_mul_of_nonneg_right ((div_lt_iff₀ hc).mp above).le (ha.trans hx.1.le)]
    dsimp only [v]; linarith [rise x hx]
  have above := stays_above_of_growing gc large dg (fun x hx up =>
    (div_nonneg (mul_nonneg hc.le (ha.trans hx.1.le)) (by norm_num)).trans (speed x hx up))
  have inc : MonotoneOn (fun x => g x-c/4*x^2) (Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (gc.sub (continuousOn_const.mul (continuousOn_id.pow 2)))
      (f' := fun x => v x-c*x/2)
    · intro x hx; rw [interior_Icc] at hx
      convert! ((dg x hx).sub (((hasDerivAt_id x).pow 2).const_mul (c/4))).hasDerivWithinAt using 1
      simp; ring
    · intro x hx; rw [interior_Icc] at hx
      exact sub_nonneg.mpr (speed x hx (above x ⟨hx.1.le,hx.2.le⟩))
  have cmp := inc (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab) ab
  change g a-c/4*a^2 ≤ g b-c/4*b^2 at cmp
  change g b ≤ _ at last
  linarith [(div_pos (mul_pos (by norm_num : (0:ℝ)<2) he) hc : 0 < 2*ε/c)]

/-- Two inward graphs with small end gaps in the far rising tail contract
all the way to the axis at an exponential rate determined by the strip. -/
theorem InwardGraphOn.axis_gap_on_rising_tail {q q' y z : ℝ → ℝ} {ε c a b R : ℝ}
    (Y : InwardGraphOn q ε (Icc 0 R) y) (Z : InwardGraphOn q ε (Icc 0 R) z)
    (qc : ContinuousOn q (Icc 0 R)) (dq : ∀ x ∈ Ioo a R, HasDerivAt q (q' x) x)
    (rise : ∀ x ∈ Ioo a R, c*x ≤ q' x) (he : 0<ε) (hc : 0<c) (ha : 0 ≤ a)
    (ab : a ≤ b) (br : b ≤ R) (lastY : q R-y R ≤ c*(R^2-b^2)/4) (lastZ : q R-z R ≤ c*(R^2-b^2)/4) :
    |y 0-z 0| ≤ 2*ε/c*Real.exp (-(c^2*(b^2-a^2)/(8*ε))) := by
  let D := 2*ε/c
  have dp : 0<D := div_pos (by positivity) hc
  have small {w : ℝ → ℝ} (W : InwardGraphOn q ε (Icc 0 R) w) (smallR : q R-w R ≤ c*(R^2-b^2)/4)
      (x : ℝ) (hx : x ∈ Icc a b) : q x-w x ≤ D := by
    let sub := Icc_subset_Icc_left (b := R) (ha.trans hx.1)
    apply (W.mono sub).gap_le_on_rising_tail (qc.mono sub)
      (fun r hr => dq r ⟨hx.1.trans_lt hr.1,hr.2⟩) (fun r hr => rise r ⟨hx.1.trans_lt hr.1,hr.2⟩)
      he hc (ha.trans hx.1) (hx.2.trans br)
    nlinarith only [smallR,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ha.trans hx.1) hx.2 2) hc.le]
  have sub : Icc a b ⊆ Icc 0 R := Icc_subset_Icc ha br
  have strip := (Y.mono sub).contract_on_strip (qc.mono sub) (Z.mono sub) he.le ha ab dp
    (fun x hx => ⟨small Y lastY x hx,small Z lastZ x hx⟩)
  have bmem : b ∈ Icc 0 R := ⟨ha.trans ab,br⟩
  have yg := small Y lastY b (right_mem_Icc.mpr ab)
  have zg := small Z lastZ b (right_mem_Icc.mpr ab)
  have endBound : |y b-z b| ≤ D := abs_le.mpr
    ⟨by linarith only [yg,Z.below b bmem],by linarith only [zg,Y.below b bmem]⟩
  have sub0 : Icc 0 a ⊆ Icc 0 R := Icc_subset_Icc_right (ab.trans br)
  have cmp := (Y.mono sub0).contract he.le le_rfl ha (qc.mono sub0) (Z.mono sub0)
  have scale : ε*(b^2-a^2)/(2*D^2) = c^2*(b^2-a^2)/(8*ε) := by dsimp [D]; field_simp; ring
  rw [scale] at strip
  exact cmp.trans (strip.trans (mul_le_mul_of_nonneg_right endBound (Real.exp_pos _).le))

/-- At a cut followed by a rising profile, the ordinary return has a small
gap controlled by its actual turning radius. -/
theorem HalfFlight.inward_gap_at_tail_cut {P : ℝ[X]} {ε σ β b T R : ℝ} (H : HalfFlight (field P ε) σ β b)
    (he : 0<ε) (unit : σ*σ=1) (zero : P.eval 0=0) (tm : T ∈ Ioo 0 H.time)
    (turn : H.path T 1=P.eval (H.path T 0)) (r0 : 0 ≤ R) (past : R<σ*H.path T 0)
    (bottom : ∀ x ∈ Icc R (σ*H.path T 0), P.eval (σ*R) ≤ P.eval (σ*x)) :
    ∃ z : ℝ → ℝ, InwardGraphOn (fun x => P.eval (σ*x)) ε (Icc 0 R) z ∧ z 0=b ∧
      P.eval (σ*R)-z R ≤ Real.sqrt (ε*((σ*H.path T 0)^2-R^2)) := by
  obtain ⟨z,Z,hit,onLeg⟩ := H.inward_graph he unit zero tm turn past
  let r := fun t => σ*H.path t 0
  have rc : ContinuousOn r (Icc T H.time) := continuousOn_const.mul
    ((continuous_apply 0).comp_continuousOn (H.solves.continuousOn.mono (Icc_subset_Icc_left tm.1.le)))
  have rEnd : r H.time=0 := by simp [r,H.finish]
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc' tm.2.le rc
    (show R ∈ Icc (r H.time) (r T) by rw [rEnd]; exact ⟨r0,past.le⟩)
  obtain ⟨u,hu,least,_,sq⟩ := H.inward_suffix he unit zero tm turn ht
  change u ∈ Icc (r t) (r T) at hu
  change ∀ x ∈ Icc (r t) (r T), P.eval (σ*u) ≤ P.eval (σ*x) at least
  change (P.eval (σ*u)-H.path t 1)^2 ≤ ε*((r T)^2-(r t)^2) at sq
  rw [eq] at hu least sq
  have same := le_antisymm (least R (left_mem_Icc.mpr past.le)) (bottom u hu)
  have onCut := onLeg t ht eq.le
  change z (r t)=H.path t 1 at onCut
  rw [eq] at onCut
  rw [same,← onCut] at sq
  exact ⟨z,Z,hit,(Real.le_sqrt_of_sq_le sq)⟩

/-- The gap across two physical cutoffs bounds each distance to the
ordinary limit. The numerical hypotheses use radii, the primitive and
the small parameter; no ordinate of either inward graph occurs in them. -/
theorem exterior_axis_cutoff_bound {P : ℝ[X]} {ε σ β b T c d K h κ a s R A : ℝ}
    (H : HalfFlight (field P ε) σ β b) {y : ℝ → ℝ}
    (Y : IncomingGraph (fun x => P.eval (σ*x)) ε h y) (divisible : X^2 ∣ P)
    (he : 0<ε) (unit : σ*σ=1) (hc : 0<c) (hd : 2<d)
    (tail : ∀ x≥K, c*x^d ≤ P.eval (σ*x)) (tm : T ∈ Ioo 0 H.time)
    (turn : H.path T 1=P.eval (H.path T 0)) (past : R<σ*H.path T 0)
    (kp : 0<κ) (ha : 0 ≤ a) (as' : a ≤ s) (sr : s ≤ R) (rA : R ≤ A) (ap : 0<A) (ka : K ≤ A)
    (rise : ∀ x ∈ Ioo a R, κ*x ≤ σ*P.derivative.eval (σ*x))
    (bottom : ∀ x≥R, P.eval (σ*R) ≤ P.eval (σ*x)) (high : P.eval (σ*R) ≤ h) (tall : 2*h ≤ c*A^d)
    (finiteEnd : Real.sqrt (ε*((σ*H.path T 0)^2-R^2)) ≤ κ*(R^2-s^2)/4)
    (infiniteEnd : Real.sqrt (ε*(A^2-R^2))+inwardTailBound ε c d A ≤ κ*(R^2-s^2)/4) :
    0 < b-ordinaryLimit P ε σ ∧ 0 < ordinaryLimit P ε σ-y 0 ∧
      (b-ordinaryLimit P ε σ)+(ordinaryLimit P ε σ-y 0)
         ≤ 2*ε/κ*Real.exp (-(κ^2*(s^2-a^2)/(8*ε))) := by
  let q := fun x : ℝ => P.eval (σ*x)
  have qc : Continuous q := P.continuous.comp (continuous_const.mul continuous_id)
  have zero : P.eval 0=0 := by obtain ⟨Q,rfl⟩ := divisible; simp
  have r0 := ha.trans (as'.trans sr)
  obtain ⟨z,Z,z0,finite⟩ := H.inward_gap_at_tail_cut he unit zero tm turn r0 past (fun x hx => bottom x hx.1)
  have least : IsLeast (q '' Ici R) (q R) := ⟨⟨R,le_refl R,rfl⟩,by rintro _ ⟨x,hx,rfl⟩; exact bottom x hx⟩
  have capped : cappedTailMinimum q h R = q R := by rw [cappedTailMinimum,least.csInf_eq,min_eq_right high]
  have cap := Y.capped_envelope qc.continuousOn he.le hc hd tail r0 rA ap ka le_rfl tall
  have ordinary := (ordinary_return_limit divisible he unit hc hd.le tail).2.2.2 β H.upper_pos
  rw [lowerHit_eq H] at ordinary
  have incoming := Y.intercept_lt_ordinary divisible he unit hc hd tail
  refine ⟨sub_pos.mpr ordinary,sub_pos.mpr incoming,?_⟩
  have cmp := Z.axis_gap_on_rising_tail (Y.graph.mono Icc_subset_Ici_self) qc.continuousOn
    (q' := fun x => σ*P.derivative.eval (σ*x)) (by
      intro x _
      convert! (P.hasDerivAt (σ*x)).comp x ((hasDerivAt_id x).const_mul σ) using 1
      simp; ring) rise he kp ha as' sr (finite.trans finiteEnd) (by
        change q R-y R ≤ _
        rw [← capped]; exact cap.2.trans infiniteEnd)
  rw [z0,abs_of_pos (sub_pos.mpr (incoming.trans ordinary))] at cmp
  linarith

/-- Common cutoff launches, terminal heights and strength threshold
for every polynomial in a family with the same tail, rising strip and
compact ceiling. The two errors are measured on actual trajectories. -/
theorem uniform_exterior_cutoffs {c d K κ a s R : ℝ} (hc : 0<c) (hd : 2<d)
    (kp : 0<κ) (ha : 0≤a) (as' : a<s) (sr : s<R) (B test : ℝ) :
    ∃ β>test, ∃ h>test, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (P : ℝ[X]) (σ : ℝ),
      X^2∣P → σ*σ=1 → (∀ x≥K, c*x^d≤P.eval (σ*x)) →
      (∀ x∈Ioo a R, κ*x≤σ*P.derivative.eval (σ*x)) →
      (∀ x≥R, P.eval (σ*R)≤P.eval (σ*x)) → (∀ x∈Icc 0 R, P.eval (σ*x)≤B) →
      ∃ (b : ℝ) (y : ℝ → ℝ), Nonempty (HalfFlight (field P ε) σ β b) ∧
        IncomingGraph (fun x => P.eval (σ*x)) ε h y ∧
        0<b-ordinaryLimit P ε σ ∧ 0<ordinaryLimit P ε σ-y 0 ∧
        (b-ordinaryLimit P ε σ)+(ordinaryLimit P ε σ-y 0)≤
          2*ε/κ*Real.exp (-(κ^2*(s^2-a^2)/(8*ε))) := by
  have sp := ha.trans_lt as'
  have rp := sp.trans sr
  have target : 0<κ*(R^2-s^2)/4 := by
    have sq := pow_lt_pow_left₀ sr sp.le (by decide : 2≠0)
    exact div_pos (mul_pos kp (sub_pos.mpr sq)) (by norm_num)
  let β := max (max test 0) (B+R^2+1)+1
  let h := max test B+1
  have βtest : test<β := by dsimp [β]; linarith [(le_max_left test 0).trans (le_max_left _ (B+R^2+1))]
  have βpos : 0<β := by dsimp [β]; linarith [(le_max_right test 0).trans (le_max_left _ (B+R^2+1))]
  have htest : test<h := by dsimp [h]; linarith [le_max_left test B]
  obtain ⟨U,up,ku,far⟩ := ((eventually_gt_atTop (0:ℝ)).and ((eventually_ge_atTop K).and
    ((tendsto_rpow_atTop (by linarith : 0<d)).eventually (eventually_gt_atTop (β/c))))).exists
  obtain ⟨A,ra,ka,tall⟩ := ((eventually_ge_atTop R).and ((eventually_ge_atTop K).and
    (eventually_tail_dominates_height hc (by linarith : 0<d) h))).exists
  have sqLimit (v : ℝ) : Tendsto (fun e : ℝ => Real.sqrt (e*v)) (𝓝 (0:ℝ)) (𝓝 0) := by
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp ((tendsto_id (x := 𝓝 (0:ℝ))).mul_const v)
  have boundLimit : Tendsto (fun e : ℝ => inwardTailBound e c d A) (𝓝 0) (𝓝 0) := by
    simpa [inwardTailBound] using ((((tendsto_id (x := 𝓝 (0:ℝ))).const_mul 2).div_const (c*(d-2))).mul_const (A^(2-d)))
  have finite := (sqLimit (U^2)).eventually_lt_const target
  have both : Tendsto (fun e : ℝ => Real.sqrt (e*(A^2-R^2))+inwardTailBound e c d A) (𝓝 0) (𝓝 0) :=
    by simpa using (sqLimit (A^2-R^2)).add boundLimit
  refine ⟨β,βtest,h,htest,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ)<1)),
    mem_nhdsWithin_of_mem_nhds finite,mem_nhdsWithin_of_mem_nhds (both.eventually_lt_const target)] with ε he e1 cut1 cut2
  intro P σ divisible unit tail rise bottom ceiling
  let q := fun x : ℝ => P.eval (σ*x)
  have high : q R≤h := (ceiling R ⟨rp.le,le_rfl⟩).trans (by dsimp [h]; linarith [le_max_right test B])
  have pos : 0<ε := he
  obtain ⟨H⟩ := (ordinary_return_limit divisible pos unit hc hd.le tail).1 β βpos
  have zero : P.eval 0=0 := by obtain ⟨Q,rfl⟩ := divisible; simp
  obtain ⟨T,tm,tv,_⟩ := H.unique_turn zero pos
  have turn := sub_eq_zero.mp tv
  have past := H.turn_past_of_launch pos unit zero tm turn ceiling (by
    dsimp [β]; nlinarith only [le_max_right (max test 0) (B+R^2+1),
      mul_le_mul_of_nonneg_right (show ε≤1 from e1.le) (sq_nonneg R)])
  let r := σ*H.path T 0
  have atT : q r≤β := by
    have cmp := H.ordinate_strictAnti pos (left_mem_Icc.mpr H.time_pos.le) ⟨tm.1.le,tm.2.le⟩ tm.1
    simpa [q,r,← mul_assoc,unit,← turn,H.start] using cmp.le
  have rU : r≤U := by
    by_contra! lt
    have gr := Real.rpow_le_rpow up.le lt.le (by linarith : 0≤d)
    have low := tail r (ku.trans lt.le)
    change c*r^d ≤ q r at low
    linarith [(div_lt_iff₀ hc).mp far,mul_le_mul_of_nonneg_left gr hc.le]
  have sq : r^2-R^2 ≤ U^2 := by linarith [pow_le_pow_left₀ (H.side T tm).le rU 2,sq_nonneg R]
  obtain ⟨y,Y⟩ := incoming_graph_exists divisible pos unit hc hd tail h
  refine ⟨_,y,⟨H⟩,Y,exterior_axis_cutoff_bound H Y divisible pos unit hc hd tail tm turn past
    kp ha as'.le sr.le ra (rp.trans_le ra) ka rise bottom high tall ?_ cut2.le⟩
  exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left sq pos.le)).trans cut1.le

/-- On a fixed rising polynomial tail, choose the high ordinary and incoming
cutoffs once for all sufficiently small restoring coefficients. Their actual
axis intercepts bracket the ordinary limit within an exponentially small
distance. Both cutoff heights can exceed any prescribed test list. -/
theorem exterior_cutoffs_at_small_strength {P : ℝ[X]} {σ c d K κ a s R : ℝ}
    (divisible : X^2 ∣ P) (unit : σ*σ=1) (hc : 0<c) (hd : 2<d)
    (tail : ∀ x≥K, c*x^d ≤ P.eval (σ*x)) (kp : 0<κ) (ha : 0≤a)
    (as' : a<s) (sr : s<R) (rise : ∀ x ∈ Ioo a R, κ*x ≤ σ*P.derivative.eval (σ*x))
    (bottom : ∀ x≥R, P.eval (σ*R) ≤ P.eval (σ*x)) (test : ℝ) :
    ∃ β>test, ∃ h>test, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ (b : ℝ) (y : ℝ → ℝ),
      Nonempty (HalfFlight (field P ε) σ β b) ∧ IncomingGraph (fun x => P.eval (σ*x)) ε h y ∧
      0 < b-ordinaryLimit P ε σ ∧ 0 < ordinaryLimit P ε σ-y 0 ∧
      (b-ordinaryLimit P ε σ)+(ordinaryLimit P ε σ-y 0) ≤
        2*ε/κ*Real.exp (-(κ^2*(s^2-a^2)/(8*ε))) := by
  let q := fun x : ℝ => P.eval (σ*x)
  have qc : Continuous q := P.continuous.comp (continuous_const.mul continuous_id)
  have rp := (ha.trans_lt as').trans sr
  obtain ⟨u,_,best⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr rp.le) qc.continuousOn
  obtain ⟨β,bp,h,hp,cuts⟩ := uniform_exterior_cutoffs (K := K) hc hd kp ha as' sr (q u) test
  exact ⟨β,bp,h,hp,cuts.mono fun ε work => work P σ divisible unit tail rise bottom (fun _ hx => best hx)⟩

end SparseLienard
