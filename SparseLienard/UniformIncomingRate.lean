module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.ExteriorLogGap

public section

/-! A shared-cut logarithmic rate for the actual incoming intercept
of a changing polynomial profile, uniformly over a compact height interval. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial MeasureTheory
open scoped Topology

set_option maxHeartbeats 800000 in
/-- The early action cut and the error constant are chosen before the
polynomial, the side, the terminal height and the small restoring strength.
The late contraction strip is built far enough out to dominate every
early capped action. A quadratic ceiling supplies the axis logarithm. -/
theorem uniform_incoming_log_rate {c d κ M K test : ℝ} (cp : 0<c) (deg : 2<d) (kp : 0<κ)
    (mp : 0 < M) (hn : 0≤test) (B V : ℝ → ℝ) (bn : ∀ x≥0, 0≤B x) (vn : ∀ x≥0, 0≤V x) :
    ∃ A>0, K≤A ∧ 2*(test+1)≤c*A^d ∧ ∃ C>0, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ (P g : ℝ[X]) (σ : ℝ), X^2∣P → σ*σ=1 →
      (∀ x, x*g.eval x=σ*P.derivative.eval (σ*x)) →
      (∀ x≥K, c*x^d≤P.eval (σ*x)) → (∀ x≥K, κ*x≤σ*P.derivative.eval (σ*x)) →
      (∀ r≥0, ∀ x∈Icc 0 r, |P.eval (σ*x)|≤B r) → (∀ r≥0, slopeVariation g r≤V r) →
      (∀ x∈Icc (0:ℝ) 1, P.eval (σ*x)≤M*x^2) →
      ∃ F : IncomingFamily (fun x => P.eval (σ*x)) ε, ∀ h∈Icc 0 test,
        |-ε*Real.log (ordinaryLimit P ε σ-F.intercept h)-
          cappedInwardAction (fun x => P.eval (σ*x)) g h A|≤C*exteriorRateError ε := by
  obtain ⟨A,ap,ka,tall⟩ := ((eventually_gt_atTop (0:ℝ)).and ((eventually_ge_atTop K).and
    (eventually_tail_dominates_height cp (by linarith : 0<d) (test+1)))).exists
  let cost := B A*V A
  have costN : 0≤cost := mul_nonneg (bn A ap.le) (vn A ap.le)
  let a := max A 1
  have aa : A≤a := le_max_left ..
  have a1 : 1≤a := le_max_right ..
  have a0 := ap.le.trans aa
  let s := a+1+8*(cost+1)/κ^2
  have widen : 0<8*(cost+1)/κ^2 := by positivity
  have sa : a<s := by dsimp [s]; linarith
  have s0 := a0.trans_lt sa
  let strip := κ^2*(s^2-a^2)/8
  have strong : cost≤ strip := by
    have wide : 8*(cost+1)≤(s-a)*κ^2 := by
      dsimp only [s]; field_simp; nlinarith only [sq_nonneg κ]
    have extra := mul_nonneg (sub_nonneg.mpr sa.le) (show 0≤ s+a-1 by linarith)
    have compare := mul_le_mul_of_nonneg_left (show s-a≤ s^2-a^2 by nlinarith only [extra]) (sq_nonneg κ)
    dsimp only [strip]; linarith only [wide,compare]
  let R := s+1
  have sr : s<R := lt_add_one _
  have rp := s0.trans sr
  obtain ⟨β,_,H,hH,cuts⟩ := uniform_exterior_cutoffs (K := K) cp deg kp a0 sa sr (B R) (test+1)
  have Hpos : 0<H := by linarith
  obtain ⟨T,aT,tT⟩ := ((eventually_ge_atTop A).and
    (eventually_tail_dominates_height cp (by linarith : 0<d) (H+1))).exists
  have tp := ap.trans_le aT
  obtain ⟨L,lp,errors⟩ := uniform_capped_action_error cp deg tp mp (T := 1) zero_lt_one
    (bn T tp.le) (vn T tp.le) tT
  let k := 2/κ
  have kpos : 0<k := div_pos (by norm_num) kp
  let C := L+V T+|Real.log (H+k)|+1
  have cn : 0<C := by dsimp [C]; linarith [vn T tp.le,abs_nonneg (Real.log (H+k))]
  refine ⟨A,ap,ka,tall,C,cn,?_⟩
  filter_upwards [cuts,errors,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ)<1))] with ε cut err ep es
  have he : 0<ε := ep
  have e1 : ε≤1 := (show ε<1 from es).le
  intro P g σ q2 unit slope tail rising compact var cone
  let q := fun x : ℝ => P.eval (σ*x)
  have pc : ContDiff ℝ 1 P.eval := by simpa using Polynomial.contDiff_aeval (𝕜 := ℝ) P 1
  have qc : ContDiff ℝ 1 q := pc.comp (contDiff_const.mul contDiff_id)
  have dz : q 0=0 := by obtain ⟨U,rfl⟩ := q2; simp [q]
  have rise (x : ℝ) (hx : x∈Ioo a R) := rising x (ka.trans (aa.trans hx.1.le))
  have rk := ka.trans (aa.trans (sa.le.trans sr.le))
  have mono : MonotoneOn q (Ici R) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici R) qc.continuous.continuousOn
      (f' := fun x => σ*P.derivative.eval (σ*x))
    · intro x _
      have der := (P.hasDerivAt (σ*x)).comp x ((hasDerivAt_id x).const_mul σ)
      convert! der.hasDerivWithinAt using 1; simp; ring
    · intro x hx; have h := interior_subset hx
      exact (mul_nonneg kp.le (rp.le.trans h)).trans (rising x (rk.trans h))
  obtain ⟨b,y,_,Y,lower,_,joint⟩ := cut P σ q2 unit tail rise (fun x hx => mono (show R∈Ici R from le_refl R) hx hx)
    (fun x hx => (le_abs_self _).trans (compact R rp.le x hx))
  let F := polynomialIncomingFamily q2 he unit cp deg tail
  refine ⟨F,?_⟩
  intro h ht
  have room : h+ε≤H := by linarith [ht.2]
  have qtail (x : ℝ) (hx : A≤x) : h≤q x := by
    have grow := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ap.le hx (by linarith : 0≤d)) cp.le
    dsimp only [q]; linarith only [tall,grow,tail x (ka.trans hx),ht.2,hn]
  have same := capped_action_cut g qc ap.le aT qtail
  let I := cappedInwardAction q g h A
  have maxI : I≤ strip := by
    have small := capped_action_bound g qc ap.le ht.1 (compact A ap.le)
    exact (le_abs_self _).trans (small.trans ((mul_le_mul_of_nonneg_left (var A ap.le) (bn A ap.le)).trans strong))
  let Z := L*exteriorRateError ε
  have Zn : 0≤Z := mul_nonneg lp.le (rateError_nonneg he.le)
  have errOn (u : ℝ) (hu : u∈Icc h (h+ε)) : cappedActionError q (F.curve u) g ε c d T≤Z :=
    err q (F.curve u) g u (F.solves u) qc.continuous.continuousOn dz (fun x hx => tail x (ka.trans (aT.trans hx)))
      (compact T tp.le) cone (var T tp.le) (ht.1.trans hu.1) (hu.2.trans room)
  rw [show -(κ^2*(s^2-a^2)/(8*ε))= -strip/ε by dsimp only [strip]; ring] at joint
  have bounds := @IncomingFamily.gap_at_common_cut P g σ ε c d K T h H (V T) b strip κ F y
    Y q2 he unit cp deg tail slope ⟨lower,joint⟩ (ka.trans aT) tp (by linarith only [tT])
    ht.1 room (var T tp.le) Z errOn
  change ε*Real.exp (-(cappedInwardAction q g h T+ε*V T+Z)/ε)≤_ ∧
    _≤H*Real.exp ((Z-cappedInwardAction q g h T)/ε)+k*ε*Real.exp (-strip/ε) at bounds
  rw [same] at bounds
  have lg := log_gap_of_exponential_bounds he e1 Zn (vn T tp.le) Hpos.le kpos maxI bounds.1 bounds.2
  apply lg.trans
  have sq : ε≤Real.sqrt ε := by
    nlinarith only [Real.sq_sqrt he.le,mul_nonneg (Real.sqrt_nonneg ε) (sub_nonneg.mpr (Real.sqrt_le_one.mpr e1))]
  have grow : ε≤exteriorRateError ε := sq.trans (le_add_of_nonneg_right (mul_nonneg he.le (abs_nonneg _)))
  have extra := mul_le_mul_of_nonneg_right grow (add_nonneg (vn T tp.le) (abs_nonneg (Real.log (H+k))))
  have logs : ε*|Real.log ε|≤exteriorRateError ε := le_add_of_nonneg_left (Real.sqrt_nonneg _)
  dsimp only [C,Z]; linarith only [extra,logs]

end SparseLienard
