module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.OrdinaryExteriorGap
public import SparseLienard.RisingTail

public section

/-! Uniform physical ordinary rate on bounded launches. The infimum
is attained over *all* turns beyond the launch turn. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial MeasureTheory
open scoped Topology NNReal

private theorem slope_at_cut {g : ℝ[X]} {r : ℝ} (rp : 0≤ r) :
    |g.eval r|≤ slopeVariation g r ∧ |g.eval 0|+(∫ x in (0:ℝ)..r, |g.derivative.eval x|)≤ slopeVariation g r := by
  have nn := intervalIntegral.integral_nonneg (μ := volume) rp (fun x _ => abs_nonneg (g.derivative.eval x))
  unfold slopeVariation; constructor <;> linarith [abs_nonneg (g.eval r),abs_nonneg (g.eval 0)]

set_option maxHeartbeats 1000000 in
theorem uniform_ordinary_log_rate {c d K κ M test : ℝ} (cp : 0<c) (deg : 2<d) (kp : 0<κ) (mp : 0 < M)
    (hn : 0≤ test) (B V : ℝ → ℝ) (bn : ∀ x≥0, 0≤ B x) (vn : ∀ x≥0, 0≤ V x) :
    ∃ C>0, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (P g : ℝ[X]) (σ : ℝ), X^2∣P → σ*σ=1 →
      (∀ x, x*g.eval x=σ*P.derivative.eval (σ*x)) →
      (∀ x≥K, c*x^d≤ P.eval (σ*x)) → (∀ x≥K, κ*x≤ σ*P.derivative.eval (σ*x)) →
      (∀ r≥0, ∀ x∈Icc 0 r, |P.eval (σ*x)|≤ B r) →
      (∀ r≥0, ∀ x∈Icc 0 r, slopeVariation g x≤ V r) →
      (∀ x∈Icc (0:ℝ) 1, P.eval (σ*x)≤ M*x^2) → ∀ h∈Ioc 0 test,
      let F := turnPotential P ε σ h
      let I := turnInwardAction (fun x => P.eval (σ*x)) g
      ∃ m≥F, (∀ u≥F, I m ≤ I u) ∧
        |-ε*Real.log (lowerHit (field P ε) σ h-ordinaryLimit P ε σ)-I m|≤ C*exteriorRateError ε := by
  have dn : 0≤ d := by linarith
  obtain ⟨a,one,ka,high⟩ := ((eventually_ge_atTop (1:ℝ)).and ((eventually_ge_atTop K).and
    (eventually_tail_dominates_height cp (by linarith : 0<d) (test+1)))).exists
  have ap := zero_lt_one.trans_le one
  let cost := B a*V a
  have cn : 0≤ cost := mul_nonneg (bn a ap.le) (vn a ap.le)
  let s := a+1+8*(cost+1)/κ^2
  have extra : 0<8*(cost+1)/κ^2 := by positivity
  have as' : a<s := by dsimp [s]; linarith
  let D := κ^2*(s^2-a^2)/8
  have strong : cost≤ D := by
    have wide : 8*(cost+1)≤(s-a)*κ^2 := by dsimp only [s]; field_simp; nlinarith only [sq_nonneg κ]
    have sq := mul_nonneg (sub_nonneg.mpr as'.le) (show 0≤ s+a-1 by linarith)
    have cmp := mul_le_mul_of_nonneg_left (show s-a≤ s^2-a^2 by nlinarith only [sq]) (sq_nonneg κ)
    dsimp only [D]; linarith only [wide,cmp]
  let R := s+1
  have sr : s<R := lt_add_one _
  have r0 := (ap.trans as').trans sr
  let target := max test (B (a+2)+(a+2)^2+1)
  obtain ⟨β,big,H,_,cuts⟩ := uniform_exterior_cutoffs (K := K) cp deg kp ap.le as' sr (B R) target
  have btest := (le_max_left test _).trans_lt big
  obtain ⟨T,tR,tK,tall⟩ := ((eventually_ge_atTop R).and ((eventually_ge_atTop K).and
    (eventually_tail_dominates_height cp (by linarith : 0<d) (β+1)))).exists
  have tp := r0.trans_le tR
  let k := 2/κ
  have kpos : 0<k := div_pos (by norm_num) kp
  let U := B T+T+k+1
  have u1 : 1≤ U := by dsimp only [U]; linarith [bn T tp.le]
  let L : ℝ≥0 := ⟨V T,vn T tp.le⟩
  let J := Real.log (max 1 (T^2/2))
  let G := Real.log U+|Real.log (16*M*(1+k*U)+1)|
  have jn : 0≤ J := Real.log_nonneg (le_max_left ..)
  have gn : 0≤ G := add_nonneg (Real.log_nonneg u1) (abs_nonneg _)
  let C := T*L+2*(L:ℝ)^2+J+G+3
  have cnst : 0<C := by dsimp only [C]; positivity
  refine ⟨C,cnst,?_⟩
  filter_upwards [cuts,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ)<1)),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0<8*M^2 by positivity))]
    with ε cut pos small room
  have he : 0<ε := pos
  have es : ε≤1 := (show ε<1 from small).le
  intro P g σ p2 unit slope tail rising compact vary cone h hh
  let q := fun x : ℝ => P.eval (σ*x)
  let F := turnPotential P ε σ
  let I := turnInwardAction q g
  let b := lowerHit (field P ε) σ
  let ℓ := ordinaryLimit P ε σ
  have p0 : P.eval 0=0 := by obtain ⟨U,rfl⟩ := p2; simp
  have pc : ContDiff ℝ 1 P.eval := by simpa using Polynomial.contDiff_aeval (𝕜 := ℝ) P 1
  have qc : ContDiff ℝ 1 q := pc.comp (contDiff_const.mul contDiff_id)
  let Q := P.comp (Polynomial.C σ*X)
  have qval (x : ℝ) : Q.eval x=q x := by simp [Q,q]
  have dq (x : ℝ) : Q.derivative.eval x=σ*P.derivative.eval (σ*x) := by
    simp [Q,derivative_comp]
  have mono : MonotoneOn Q.eval (Ici a) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici a) Q.continuous.continuousOn
    (fun x _ => (Q.hasDerivAt x).hasDerivWithinAt) (fun x hx => by
      have ax : a≤ x := interior_subset hx
      rw [dq]; exact (mul_nonneg kp.le (ap.le.trans ax)).trans (rising x (ka.trans ax)))
  obtain ⟨b',y,⟨highFlight⟩,_,bL,low,joint⟩ := cut P σ p2 unit tail (fun x hx => rising x (ka.trans hx.1.le))
    (fun x rx => by
      change q R≤ q x; rw [← qval,← qval]; exact mono (as'.le.trans sr.le) (as'.le.trans (sr.le.trans rx)) rx)
    (fun x hx => (le_abs_self _).trans (compact R r0.le x hx))
  have eq : b β=b' := lowerHit_eq highFlight
  obtain ⟨t,ht,tr,_⟩ := highFlight.unique_turn p0 he
  let r := σ*highFlight.path t 0
  have rp : 0<r := highFlight.side t ht
  have rT : r≤ T := highFlight.turn_radius_le_of_power_tail he unit ht (sub_eq_zero.mp tr) cp dn tp.le
    (fun x hx => tail x (tK.trans hx)) (by linarith [hn,btest])
  have ar : a+2<r := highFlight.turn_past_of_launch he unit p0 ht (sub_eq_zero.mp tr)
    (fun x hx => (le_abs_self _).trans (compact (a+2) (by linarith) x hx)) (by
      linarith only [(le_max_right test _).trans_lt big,mul_le_mul_of_nonneg_right es (sq_nonneg (a+2))])
  have pot : F β=r^2/2 := by dsimp only [F]; rw [highFlight.turnPotential_eq he p0 ht (sub_eq_zero.mp tr)]; dsimp [r]; rw [mul_pow,sq σ,unit,one_mul]
  have Hh := ((ordinary_return_limit p2 he unit cp deg.le tail).1 h hh.1).some
  obtain ⟨t0,hit,turn,_⟩ := Hh.unique_turn p0 he
  let r0' := σ*Hh.path t0 0
  have positiveR : 0<r0' := Hh.side t0 hit
  have ra : r0'≤ a := Hh.turn_radius_le_of_power_tail he unit hit (sub_eq_zero.mp turn) cp dn ap.le
    (fun x hx => tail x (ka.trans hx)) (by linarith [hh.2])
  have pstart : F h=r0'^2/2 := by dsimp only [F]; rw [Hh.turnPotential_eq he p0 hit (sub_eq_zero.mp turn)]; dsimp [r0']; rw [mul_pow,sq σ,unit,one_mul]
  have sqA := pow_le_pow_left₀ positiveR.le ra 2
  have sqB := pow_le_pow_left₀ (show 0≤ a+2 by linarith) ar.le 2
  have endR : F β≤ T^2/2 := by rw [pot]; linarith only [pow_le_pow_left₀ rp.le rT 2]
  have span : ε≤ F β-F h := by rw [pot,pstart]; nlinarith only [es,sqA,sqB,one]
  obtain ⟨m,hm,least,finite⟩ := finite_ordinary_log_rate p2 he unit cp deg.le tail hh.1 (hh.2.trans_lt btest)
    tp.le slope L (fun x hx => (slope_at_cut hx.1).1.trans (vary T tp.le x hx))
    (fun x hx => (slope_at_cut hx.1).2.trans (vary T tp.le x hx)) endR span
  change ∀ u∈Icc (F h) (F β), I m≤I u at least
  have minimum (u : ℝ) (hu : F h≤ u) : I m≤ I u := by
    rcases le_total u (F β) with mid|past
    · exact least u ⟨hu,mid⟩
    · have pu : r≤ Real.sqrt (2*u) := (Real.le_sqrt rp.le (by linarith only [past,pot,sq_nonneg r])).mpr (by linarith only [past,pot])
      have grow := inwardAction_tail_growth Q g rp pu kp.le (fun x => (dq x).trans (slope x).symm)
        (fun x hx => by rw [dq]; exact rising x (ka.trans ((show a≤ r by linarith).trans hx.1)))
      have nn := mul_nonneg (sq_nonneg κ) (div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ rp.le pu 2)) (by norm_num : 0≤(2:ℝ)))
      rw [show Q.eval=q from funext qval] at grow
      have endVal : I (F β)=inwardAction q g r := by dsimp [I,turnInwardAction]; rw [pot,show 2*(r^2/2)=r^2 by ring,Real.sqrt_sq rp.le]
      exact (least _ (right_mem_Icc.mpr (hm.1.trans hm.2))).trans (by rw [endVal]; dsimp [I,turnInwardAction]; linarith only [grow,nn])
  have testCost : I m≤ D := by
    have core := inwardAction_size_on_cut g qc positiveR.le (bn a ap.le) (fun x hx => compact a ap.le x ⟨hx.1,hx.2.trans ra⟩)
    have smallCost := core.trans (mul_le_mul_of_nonneg_left (vary a ap.le r0' ⟨positiveR.le,ra⟩) (bn a ap.le))
    have startVal : I (F h)=inwardAction q g r0' := by dsimp only [I,turnInwardAction]; rw [pstart,show 2*(r0'^2/2)=r0'^2 by ring,Real.sqrt_sq positiveR.le]
    exact (minimum _ le_rfl).trans (startVal ▸ (le_abs_self _).trans (smallCost.trans strong))
  let Z := Real.sqrt ε*T*L+2*(L:ℝ)^2*ε+ε*(|Real.log ε|+J)
  have zn : 0≤ Z := by dsimp only [Z]; positivity
  have lβ : ℓ<b β := by rw [eq]; exact sub_pos.mp bL
  have smaller : b β<b h := eq ▸ Hh.lower_lt_of_launch highFlight he unit p2 (hh.2.trans_lt btest)
  have smallGap : b β-ℓ≤ k*ε*Real.exp (-D/ε) := by
    rw [eq]; apply (le_of_lt (lt_add_of_pos_right _ low)).trans (joint.trans_eq ?_)
    rw [show -(κ^2*(s^2-a^2)/(8*ε))= -D/ε by dsimp only [D]; ring]
    dsimp only [k]; ring
  have floor : -ℓ≤ U := by
    have axis := highFlight.lower_abs_on_cut he es unit p0 ht (sub_eq_zero.mp tr) rT (compact T tp.le)
    have dn' : 0≤ D := cn.trans strong
    have ex := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr dn') he.le)
    have tiny := mul_le_mul (mul_le_of_le_one_right kpos.le es) ex (Real.exp_pos _).le kpos.le
    rw [eq] at smallGap; dsimp only [U]; linarith only [axis,smallGap,tiny]
  have axis := ordinaryLimit_axis_gap_of_quadratic p2 he unit cp deg tail mp zero_le_one (by simpa using (show ε<8*M^2 from room).le) cone
  have realBound := ordinary_gap_from_squared_cut he es lβ smaller Hh.lower_neg u1 kpos mp axis floor zn testCost smallGap finite
  have root := Real.sqrt_nonneg ε
  have rootBound : ε≤ Real.sqrt ε := by nlinarith only [Real.sq_sqrt he.le,mul_nonneg root (sub_nonneg.mpr (Real.sqrt_le_one.mpr es))]
  have errN := rateError_nonneg he.le
  have rootE : Real.sqrt ε≤ exteriorRateError ε := le_add_of_nonneg_right (mul_nonneg he.le (abs_nonneg _))
  have eE := rootBound.trans rootE
  have logE : ε*|Real.log ε|≤ exteriorRateError ε := le_add_of_nonneg_left root
  refine ⟨m,hm.1,minimum,realBound.trans ?_⟩
  dsimp only [Z,C,G] at *
  nlinarith only [mul_le_mul_of_nonneg_left rootE (mul_nonneg tp.le L.coe_nonneg),
    mul_le_mul_of_nonneg_left eE (sq_nonneg (L:ℝ)),mul_le_mul_of_nonneg_left eE jn,
    mul_le_mul_of_nonneg_left eE gn,logE,errN]

end SparseLienard
