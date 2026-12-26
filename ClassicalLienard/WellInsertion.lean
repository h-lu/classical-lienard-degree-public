module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.WellReversal
public import ClassicalLienard.Incoming
public import SparseLienard.DepthConvergence

@[expose] public section

noncomputable section
namespace ClassicalLienard.Well
open Set Filter Polynomial MeasureTheory SparseLienard
open scoped Topology ContDiff

def insert (P : ℝ[X]) (m : ℕ) (c s Q : ℝ) := P+monomial (m+1) (s*c/Q)+monomial (m+2) (c/Q^2)

theorem insert_side (E O : ℝ[X]) (m : ℕ) (s β a c Q : ℝ) :
    appendEven E m c Q + C s*appendOdd O m β a c Q = insert (E+C s*O) m c (-s*β*a) Q := by
  unfold insert appendEven appendOdd
  rw [mul_add,C_mul_monomial]
  have eq : s*(-β*a*c/Q)=(-s*β*a)*c/Q := by ring
  rw [eq]; abel

theorem insert_eval (P : ℝ[X]) (m : ℕ) (c s Q z : ℝ) :
    (insert P m c s Q).eval z=P.eval z+c*z^m*(s*(z/Q)+(z/Q)^2) := by
  simp only [insert,eval_add,eval_monomial,pow_add]; ring

def normalized (P : ℝ[X]) (m : ℕ) (c s t v : ℝ) :=
  model m s v+dilatedRemainder P.eraseLead m t v/c

theorem normalized_smooth (P : ℝ[X]) (m : ℕ) (c s : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ×ℝ => normalized P m c s p.1 p.2) := by
  unfold normalized model dilatedRemainder
  fun_prop

theorem normalized_zero {P : ℝ[X]} {m : ℕ} (degree : P.natDegree=m) (pos : 0 < m) (c s v : ℝ) :
    normalized P m c s 0 v=model m s v := by
  have d : P.eraseLead.natDegree < P.natDegree := by have := P.eraseLead_natDegree_le; omega
  simp only [normalized,dilatedRemainder_zero (d.trans_eq degree),zero_div,add_zero]

theorem normalized_eq {P : ℝ[X]} {m : ℕ} (degree : P.natDegree=m) (pos : 0 < m) (cp : 0 < P.leadingCoeff)
    {Q : ℝ} (qp : 0<Q) (s v : ℝ) :
    normalized P m P.leadingCoeff s Q⁻¹ v=(insert P m P.leadingCoeff s Q).eval (Q*v)/(P.leadingCoeff*Q^m) := by
  have d : P.eraseLead.natDegree < P.natDegree := by have := P.eraseLead_natDegree_le; omega
  have dec : P.eraseLead+C P.leadingCoeff*X^m=P := degree ▸ P.eraseLead_add_C_mul_X_pow
  have ev := congrArg (eval (Q*v)) dec
  simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X,mul_pow] at ev
  rw [insert_eval,normalized,dilatedRemainder_inverse (d.trans_eq degree).le qp,← ev]
  simp only [model,mul_pow]
  field_simp
  ring

/-- A single radius-independent power minorant valid at all z≥0.
It controls both the old negative samples and the new well-scale integral. -/
theorem insertion_minorant {P : ℝ[X]} {m : ℕ} (degree : P.natDegree=m) (hm : 0 < m) (cp : 0<P.leadingCoeff)
    {a s : ℝ} (ap : 0<a) (small : a<2) (side : s=a ∨ s= -a) :
    let c := P.leadingCoeff
    let d := (1-a/2)/2
    ∃ K ≥ (0:ℝ), ∀ Q > 0, ∀ z ≥ 0, c*d*z^m-K ≤ (insert P m c s Q).eval z := by
  let c := P.leadingCoeff
  let d := (1-a/2)/2
  have dp : 0<d := by dsimp [d]; linarith
  have er : P.eraseLead.natDegree < P.natDegree := by have := P.eraseLead_natDegree_le; omega
  obtain ⟨Z,tail⟩ := eventually_atTop.mp (polynomial_remainder_on_tail (er.trans_eq degree) (mul_pos cp dp))
  have pc := P.eraseLead.continuous.abs
  obtain ⟨M,core⟩ := isCompact_Icc.exists_bound_of_continuousOn (s:=Icc 0 (max 0 Z)) pc.continuousOn
  let K := max 0 M
  have kp : 0 ≤ K := le_max_left .. 
  have minor (z : ℝ) (zp : 0 ≤ z) : -K-c*d*z^m ≤ P.eraseLead.eval z := by
    by_cases big : Z ≤ z
    · have := tail z big
      linarith only [(abs_le.mp this).1,kp]
    · have inner := core z (show z ∈ Icc 0 (max 0 Z) from ⟨zp,(not_le.mp big).le.trans (le_max_right ..)⟩)
      rw [Real.norm_eq_abs,abs_abs] at inner
      linarith only [(abs_le.mp inner).1,le_max_right (0:ℝ) M,mul_nonneg (mul_nonneg cp.le dp.le) (pow_nonneg zp m)]
  have dec : P.eraseLead+C c*X^m=P := degree ▸ P.eraseLead_add_C_mul_X_pow
  refine ⟨K,kp,fun Q qp z zp => ?_⟩
  have u := div_nonneg zp qp.le
  have quad : 2*d ≤ 1+s*(z/Q)+(z/Q)^2 := by
    rcases side with rfl|rfl
    · dsimp [d]; nlinarith only [ap.le,mul_nonneg ap.le u,sq_nonneg (z/Q)]
    · have floor := mul_nonneg (show 0≤1-a/2 by linarith) (sq_nonneg (z/Q))
      have shape := mul_nonneg (div_nonneg ap.le (by norm_num : (0:ℝ)≤2)) (sq_nonneg (z/Q-1))
      dsimp [d]; nlinarith only [floor,shape]
  have cap := mul_le_mul_of_nonneg_left quad (mul_nonneg cp.le (pow_nonneg zp m))
  have ev := congrArg (eval z) dec
  simp only [eval_add,eval_mul,eval_C,eval_X,eval_pow] at ev
  change c*d*z^m-K ≤ (insert P m c s Q).eval z
  rw [insert_eval,← ev]
  linarith only [cap,minor z zp]

private theorem integrable_majorant {m : ℕ} (hm : 2 < m) {a c : ℝ} (ap : 0<a) (cp : 0<c) :
    IntegrableOn (fun v : ℝ => v/(a+c*v^m)) (Ioi 0) := by
  have cont : Continuous (fun v : ℝ => c*v^m) := by fun_prop
  simpa only [sub_neg_eq_add,add_comm] using radialMass_integrable cont (k:= -a) (by linarith)
    (fun v h => by linarith [mul_nonneg cp.le (pow_nonneg h m)]) cp (by exact_mod_cast hm : (2:ℝ) < m)
    (K:=0) (fun v _ => by simp only [Real.rpow_natCast,le_refl])

set_option maxHeartbeats 800000 in
/-- The new negative sample in Proposition 4.3, at the actual physical
height w=c·Q^m. The positive normalization is c·Q^m/Q². -/
theorem new_mass_limit {P : ℝ[X]} {m : ℕ} (degree : P.natDegree=m) (hm : 2 < m) (cp : 0<P.leadingCoeff)
    {a s : ℝ} (ap : 0<a) (small : a<2) (side : s=a ∨ s= -a) :
    let c := P.leadingCoeff
    Tendsto (fun Q : ℝ => (c*Q^m/Q^2)*radialMass (fun z => (insert P m c s Q).eval z) (-(c*Q^m)))
      atTop (𝓝 (∫ v in Ioi (0:ℝ), v/(1+model m s v))) := by
  let c := P.leadingCoeff
  let d := (1-a/2)/2
  let N := normalized P m c s
  have dp : 0 < d := by dsimp [d]; linarith
  have deg : 0 < m := by omega
  obtain ⟨K,kp,floor⟩ := insertion_minorant degree deg cp ap small side
  have pos := eventually_gt_atTop (0:ℝ)
  have far := ((tendsto_pow_atTop (by omega : m≠0)).const_mul_atTop cp).eventually_ge_atTop (2*K)
  have major (Q : ℝ) (qp : 0<Q) (high : 2*K ≤ c*Q^m) (v : ℝ) (vp : 0≤v) :
      1/2+d*v^m ≤ 1+N Q⁻¹ v := by
    rw [show N Q⁻¹ v=_ from normalized_eq degree deg cp qp s v]
    have l := floor Q qp (Q*v) (mul_nonneg qp.le vp)
    change c*d*(Q*v)^m-K ≤ (insert P m c s Q).eval (Q*v) at l
    rw [mul_pow] at l
    have sz : 0 < c*Q^m := mul_pos cp (pow_pos qp _)
    change _ ≤ 1+(insert P m c s Q).eval (Q*v)/(c*Q^m)
    suffices 1/2+d*v^m-1 ≤ (insert P m c s Q).eval (Q*v)/(c*Q^m) by linarith only [this]
    apply (le_div_iff₀ sz).mpr
    linarith only [l,high]
  have conv (v : ℝ) : Tendsto (fun Q : ℝ => N Q⁻¹ v) atTop (𝓝 (model m s v)) := by
    have params : Tendsto (fun Q : ℝ => (Q⁻¹,v)) atTop (𝓝 ((0,v):ℝ×ℝ)) :=
      tendsto_inv_atTop_zero.prodMk_nhds tendsto_const_nhds
    have both : Tendsto (fun z : ℝ×ℝ => normalized P m c s z.1 z.2) (𝓝 ((0,v):ℝ×ℝ)) (𝓝 (normalized P m c s 0 v)) :=
      (normalized_smooth P m c s).continuous.tendsto (0,v)
    have L := both.comp params
    change Tendsto (fun Q : ℝ => normalized P m c s Q⁻¹ v) atTop (𝓝 (normalized P m c s 0 v)) at L
    rwa [normalized_zero degree deg c s v] at L
  have integral := tendsto_integral_filter_of_dominated_convergence (μ:=volume.restrict (Ioi (0:ℝ)))
    (F:=fun Q v : ℝ => v/(1+N Q⁻¹ v)) (fun v => v/(1/2+d*v^m))
    (.of_forall (fun Q => by
      have cont := (normalized_smooth P m c s).continuous.comp (continuous_const.prodMk continuous_id : Continuous (fun x : ℝ => (Q⁻¹,x)))
      exact measurable_id.div (measurable_const.add cont.measurable) |>.aestronglyMeasurable))
    (by
      filter_upwards [pos,far] with Q qp high
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with v hv
      have vp : 0<v := hv
      have good : 0 < 1/2+d*v^m := by positivity
      have cmp := major Q qp high v vp.le
      rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg vp.le (good.trans_le cmp).le)]
      exact div_le_div_of_nonneg_left vp.le good cmp)
    (integrable_majorant hm (by norm_num) dp) (by
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with v hv
      have posm : 0 ≤ model m s v := (mul_nonneg (mul_nonneg (by linarith : 0≤1-a/2)
        (pow_nonneg (show 0<v from hv).le m)) (by positivity)).trans (model_floor ap.le (show 0<v from hv).le m side)
      exact (tendsto_const_nhds (x:=v)).div ((conv v).const_add 1) (by linarith))
  apply integral.congr'
  filter_upwards [pos] with Q qp
  have sz := mul_pos cp (pow_pos qp m)
  let f := fun z : ℝ => z/((insert P m c s Q).eval z+c*Q^m)
  have scale := integral_comp_mul_left_Ioi' f 0 qp
  rw [mul_zero,smul_eq_mul] at scale
  have eq (v : ℝ) : v/(1+N Q⁻¹ v) = (c*Q^m/Q)*f (Q*v) := by
    change _ = _*((Q*v)/((insert P m c s Q).eval (Q*v)+c*Q^m))
    rw [show N Q⁻¹ v=_ from normalized_eq degree deg cp qp s v]
    change v/(1+_/(c*Q^m))=_
    rw [show 1+((insert P m c s Q).eval (Q*v))/(c*Q^m) = (c*Q^m+(insert P m c s Q).eval (Q*v))/(c*Q^m) by rw [add_div,div_self sz.ne']]
    simp only [add_comm (c*Q^m),div_div_eq_mul_div]
    field_simp
  simp only [eq,integral_const_mul]
  change _=(c*Q^m/Q^2)*∫ z in Ioi (0:ℝ), z/((insert P m c s Q).eval z- -(c*Q^m))
  simp only [sub_neg_eq_add]
  change _=(c*Q^m/Q^2)*∫ z in Ioi (0:ℝ), f z
  rw [← scale]
  field_simp

/-- Inserting the remote pair preserves the mass at every old fixed
negative sample of the positive profile. -/
theorem old_mass_limit {P : ℝ[X]} {m : ℕ} (degree : P.natDegree=m) (hm : 2 < m) (cp : 0<P.leadingCoeff)
    (nonneg : ∀ z≥0, 0 ≤ P.eval z) {w a s : ℝ} (wp : 0<w) (ap : 0<a) (small : a<2) (side : s=a ∨ s= -a) :
    let c := P.leadingCoeff
    Tendsto (fun Q => radialMass (fun z => (insert P m c s Q).eval z) (-w)) atTop (𝓝 (radialMass P.eval (-w))) := by
  let c := P.leadingCoeff
  let d := (1-a/2)/2
  have dp : 0<d := by dsimp [d]; linarith
  obtain ⟨K,_,floor⟩ := insertion_minorant degree (by omega) cp ap small side
  obtain ⟨Z,zp,tail⟩ := ((eventually_gt_atTop (1:ℝ)).and
    (((tendsto_pow_atTop (by omega : m≠0)).const_mul_atTop (half_pos (mul_pos cp dp))).eventually_ge_atTop K)).exists
  let k := min (c*d/2) (w/(4*Z^m))
  have kp : 0<k := lt_min (half_pos (mul_pos cp dp)) (by have := zero_lt_one.trans zp; positivity)
  have loss : Tendsto (fun Q : ℝ => c * |s| * Z^(m+1)/Q) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have major : ∀ᶠ Q : ℝ in atTop, ∀ z ≥ 0, w/2+k*z^m ≤ w+(insert P m c s Q).eval z := by
    filter_upwards [eventually_gt_atTop (0:ℝ),loss.eventually_lt_const (by linarith : 0<w/4)] with Q qp compact z zp'
    rcases le_total Z z with big|inner
    · have power := pow_le_pow_left₀ (zero_lt_one.trans zp).le big m
      have min := mul_le_mul_of_nonneg_right (min_le_left (c*d/2) (w/(4*Z^m))) (pow_nonneg zp' m)
      have floor' : c*d*z^m-K ≤ (insert P m c s Q).eval z := floor Q qp z zp'
      have tall := (show K ≤ (c*d/2)*Z^m from tail).trans (mul_le_mul_of_nonneg_left power (half_pos (mul_pos cp dp)).le)
      change w/2+k*z^m ≤ _
      linarith only [min,tall,floor',wp]
    · have zpos := zero_lt_one.trans zp
      have power := pow_le_pow_left₀ zp' inner m
      have upper : k*z^m ≤ w/4 := by
        apply (mul_le_mul (min_le_right ..) power (pow_nonneg zp' m) (div_pos wp (by positivity)).le).trans_eq
        field_simp
      have neg : -(c * |s| * Z^(m+1)/Q) ≤ s*c/Q*z^(m+1) := by
        have h := mul_le_mul (neg_le_abs s) (pow_le_pow_left₀ zp' inner (m+1)) (pow_nonneg zp' _) (abs_nonneg s)
        have mult := mul_le_mul_of_nonneg_left h (div_pos cp qp).le
        change c/Q*(-s*z^(m+1)) ≤ c/Q*(|s| * Z^(m+1)) at mult
        calc
          -(c * |s| * Z^(m+1)/Q) = -(c/Q*(|s| * Z^(m+1))) := by ring
          _ ≤ -(c/Q*(-s*z^(m+1))) := neg_le_neg mult
          _ = _ := by ring
      simp only [insert,eval_add,eval_monomial]
      linarith only [upper,compact,neg,nonneg z zp',mul_nonneg (div_pos cp (sq_pos_of_pos qp)).le (pow_nonneg zp' (m+2)),wp]
  have conv (z : ℝ) : Tendsto (fun Q : ℝ => (insert P m c s Q).eval z) atTop (𝓝 (P.eval z)) := by
    have one : Tendsto (fun Q : ℝ => z/Q) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa only [insert_eval,zero_pow (by decide : 2≠0),mul_zero,zero_add,add_zero] using
      (((one.const_mul s).add (one.pow 2)).const_mul (c*z^m)).const_add (P.eval z)
  apply tendsto_integral_filter_of_dominated_convergence (fun z : ℝ => z/(w/2+k*z^m))
  · exact .of_forall (fun Q => measurable_id.div ((insert P m c s Q).continuous.measurable.sub measurable_const) |>.aestronglyMeasurable)
  · filter_upwards [major] with Q hQ
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with z hz
    have zpos : 0<z := hz
    have good : 0<w/2+k*z^m := by positivity
    have cmp := hQ z zpos.le
    rw [Real.norm_eq_abs,sub_neg_eq_add,add_comm _ w,abs_of_nonneg (div_nonneg zpos.le (good.trans_le cmp).le)]
    exact div_le_div_of_nonneg_left zpos.le good cmp
  · exact integrable_majorant hm (half_pos wp) kp
  · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with z hz
    exact (tendsto_const_nhds (x:=z)).div ((conv z).sub_const (-w)) (by linarith [nonneg z (show 0<z from hz).le])

private theorem model_masses_order {m : ℕ} (hm : 2 < m) {a : ℝ} (ap : 0<a) (small : a<2) :
    (∫ v in Ioi (0:ℝ), v/(1+model m a v)) < ∫ v in Ioi (0:ℝ), v/(1+model m (-a) v) := by
  have cp : 0<1-a/2 := by linarith
  have int {s : ℝ} (side : s=a ∨ s= -a) : IntegrableOn (fun v => v/(1+model m s v)) (Ioi 0) := by
    have floor (z : ℝ) (zp : 0≤z) : (1-a/2)*z^m ≤ model m s z := by
      apply le_trans _ (model_floor ap.le zp m side)
      have v := mul_nonneg (mul_nonneg cp.le (pow_nonneg zp m)) (sq_nonneg z)
      linarith only [v]
    have cont : Continuous (model m s) := by unfold model; fun_prop
    simpa only [sub_neg_eq_add,add_comm] using radialMass_integrable cont (k:= -1) (by norm_num)
      (fun z zp => by linarith only [floor z zp,mul_nonneg cp.le (pow_nonneg zp m)]) cp
      (by exact_mod_cast hm : (2:ℝ) < m) (K:=0) (fun z zp => by simpa only [Real.rpow_natCast] using floor z zp)
  have mass := negative_mass (m:=m) hm ap small (w:=1) zero_lt_one
  have eq (z : ℝ) : z*((1+model m a z)⁻¹-(1+model m (-a) z)⁻¹) = z/(1+model m a z)-z/(1+model m (-a) z) := by ring
  simpa only [eq,integral_sub (int (.inl rfl)) (int (.inr rfl)),sub_neg] using mass

/-- One large radius keeps an entire finite old negative list and yields the
opposite new terminal sign β at w=c Q^m. The two polynomials here are the
old signed profiles E+C and E-C, with their common degree and leading term. -/
theorem insert_negative_list {P M : ℝ[X]} {m k : ℕ} (pd : P.natDegree=m) (md : M.natDegree=m)
    (hm : 2 < m) (cp : 0 < P.leadingCoeff) (lc : M.leadingCoeff=P.leadingCoeff)
    (pf : ∀ z≥0, 0 ≤ P.eval z) (mf : ∀ z≥0, 0 ≤ M.eval z)
    {a β : ℝ} (ap : 0<a) (small : a<2) (sign : β=1 ∨ β= -1)
    (w : Fin k → ℝ) (wp : ∀ i, 0<w i) (ne : ∀ i, radialMass P.eval (-w i) ≠ radialMass M.eval (-w i)) :
    let c := P.leadingCoeff
    let Δ := fun Q h => radialMass (insert P m c (-β*a) Q).eval (-h)-radialMass (insert M m c (β*a) Q).eval (-h)
    ∀ᶠ Q in atTop, 0 < β*Δ Q (c*Q^m) ∧
      ∀ i, w i < c*Q^m ∧ 0 < (radialMass P.eval (-w i)-radialMass M.eval (-w i))*Δ Q (w i) := by
  have cm : 0 < M.leadingCoeff := lc ▸ cp
  have sp : -β*a=a ∨ -β*a= -a := by rcases sign with rfl|rfl <;> simp
  have sm : β*a=a ∨ β*a= -a := by rcases sign with rfl|rfl <;> simp
  have Lp := new_mass_limit pd hm cp ap small sp
  have Lm := new_mass_limit md hm cm ap small sm
  simp only [lc] at Lm
  have order := model_masses_order hm ap small
  let c := P.leadingCoeff
  let Δ := fun Q h => radialMass (insert P m c (-β*a) Q).eval (-h)-radialMass (insert M m c (β*a) Q).eval (-h)
  have signLimit : 0 < β*((∫ v in Ioi (0:ℝ), v/(1+model m (-β*a) v))-(∫ v in Ioi (0:ℝ), v/(1+model m (β*a) v))) := by
    rcases sign with rfl|rfl <;> simp only [one_mul,neg_one_mul,neg_neg]
    · exact sub_pos.mpr order
    · linarith only [order]
  have large : ∀ᶠ Q in atTop, 0 < β*Δ Q (c*Q^m) := by
    filter_upwards [tendsto_const_nhds.eventually_lt ((Lp.sub Lm).const_mul β) signLimit,
      eventually_gt_atTop (0:ℝ)] with Q h qp
    change 0 < β*((c*Q^m/Q^2)*_-(c*Q^m/Q^2)*_) at h
    rw [← mul_sub, mul_left_comm] at h
    exact pos_of_mul_pos_right h (div_pos (mul_pos cp (pow_pos qp m)) (sq_pos_of_pos qp)).le
  have old (i : Fin k) : ∀ᶠ Q in atTop, w i < c*Q^m ∧
      0 < (radialMass P.eval (-w i)-radialMass M.eval (-w i))*Δ Q (w i) := by
    have p := old_mass_limit pd hm cp pf (wp i) ap small sp
    have v := old_mass_limit md hm cm mf (wp i) ap small sm
    simp only [lc] at v
    have test := (p.sub v).const_mul (radialMass P.eval (-w i)-radialMass M.eval (-w i))
    exact (((tendsto_pow_atTop (by omega : m≠0)).const_mul_atTop cp).eventually_gt_atTop (w i)).and
      (tendsto_const_nhds.eventually_lt test (mul_self_pos.mpr (sub_ne_zero.mpr (ne i))))
  exact large.and (eventually_all.mpr old)

end ClassicalLienard.Well
