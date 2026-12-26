module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.RegularSamples
public import ClassicalLienard.TailMass
public import SparseLienard.ScaledRadialAction
public import SparseLienard.VanishingPowers
import all ClassicalLienard.TailMass

@[expose] public section

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard MeasureTheory
open scoped Topology
open private polynomial_ratio from ClassicalLienard.TailMass

def addPower (P : ℝ[X]) (k : ℕ) (u : ℝ) := P+C u*X^k

@[simp] theorem addPower_eval (P : ℝ[X]) (k : ℕ) (t x : ℝ) : (addPower P k t).eval x=P.eval x+t*x^k := by
  simp [addPower]

private theorem power_tail {P : ℝ[X]} {m k : ℕ} (deg : P.natDegree=m) (cp : 0<P.leadingCoeff) :
    let d := P.leadingCoeff/4
    ∃ B≥(1:ℝ), ∀ z≥B, ∀ u : ℝ, |u|≤d → (0≤u ∨ k ≤ m) → d*z^m≤(addPower P k u).eval z := by
  intro d
  have dp : 0<d := by dsimp [d]; positivity
  have nz : P≠0 := fun e => cp.ne' (by simp [e])
  have ratio := (polynomial_ratio nz deg).eventually_const_lt (by dsimp [d]; linarith : 2*d<P.leadingCoeff)
  obtain ⟨B,ok⟩ := (ratio.and (eventually_ge_atTop (1:ℝ))).exists_forall_of_atTop
  refine ⟨B,(ok B le_rfl).2,?_⟩
  intro z hz u small side
  have one := (ok z hz).2
  have zp := zero_lt_one.trans_le one
  have main := (lt_div_iff₀ (pow_pos zp m)).mp (ok z hz).1
  rw [addPower_eval]
  rcases side with pos|short
  · linarith only [main,mul_nonneg dp.le (pow_nonneg zp.le m),mul_nonneg pos (pow_nonneg zp.le k)]
  · have cap := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one short) dp.le
    have low := mul_le_mul_of_nonneg_right (abs_le.mp small).1 (pow_nonneg zp.le k)
    linarith only [main,cap,low]

private theorem power_family (P : ℝ[X]) (k : ℕ) :
    ∃ F : ℝ[X][X], ∀ u : ℝ, specialize F u=addPower P k u := by
  refine ⟨twoPowerFamily P 1 0 1 1 k 1,?_⟩
  intro u
  simp [specialize_twoPowerFamily,addPower]

/-- Both forms of perturbation in Lemma 3.2(ii). Positive coefficients
can have degree above the old one. Coefficients of either sign can
perturb any power below the old leading degree. -/
theorem power_positive_at_crossing {ι : Type*} {l : Filter ι} {t : ι → ℝ} {P : ℝ[X]} {m k : ℕ}
    (deg : P.natDegree=m) (mp : 0 < m) (kp : 0<k) (cp : 0<P.leadingCoeff) (zero : P.eval 0=0)
    (lim : Tendsto t l (𝓝 0)) (kind : ∀ᶠ i in l, 0≤t i ∨ k ≤ m)
    {Y : ℝ} (yp : 0<Y) (first : FirstCrossing P 1 Y (firstEntry P Y)) :
    let Q := fun i => addPower P k (t i)
    (RegularLevel P Y → ∀ᶠ i in l, RegularLevel (Q i) Y) ∧
    (∀ᶠ i in l, FirstCrossing (Q i) 1 Y (firstEntry (Q i) Y)) ∧
    Tendsto (fun i => upperCostAt (Q i) (Q i).derivative.divX Y) l (𝓝 (upperCostAt P P.derivative.divX Y)) ∧
    Tendsto (fun i => incomingCost (Q i) (Q i).derivative.divX Y) l (𝓝 (incomingCost P P.derivative.divX Y)) := by
  intro Q
  obtain ⟨F,spec⟩ := power_family P k
  let U := specialize F
  let G := specialize F.derivative.divX
  have uz : U 0=P := by simp [U,spec,addPower]
  have gz (u : ℝ) : G u=(U u).derivative.divX := by simp [U,G]
  have dcont : Continuous (fun p : ℝ×ℝ => (U p.1).derivative.eval p.2) := by
    simpa only [U,specialize_derivative] using (specialize_smooth F.derivative).continuous
  have gcont : Continuous (fun p : ℝ×ℝ => (G p.1).derivative.eval p.2) := by
    simpa only [G,specialize_derivative] using (specialize_smooth F.derivative.divX.derivative).continuous
  let d := P.leadingCoeff/4
  have dp : 0<d := by dsimp [d]; positivity
  obtain ⟨B,one,floor⟩ := power_tail (k:=k) deg cp
  have big := (tendsto_pow_atTop (α:=ℝ) mp.ne').const_mul_atTop dp
  obtain ⟨S,barrier⟩ := ((big.eventually_ge_atTop (Y+1)).and (eventually_ge_atTop B)).exists_forall_of_atTop
  have grow := P.tendsto_atTop_of_leadingCoeff_nonneg (natDegree_pos_iff_degree_pos.mp (deg ▸ mp)) cp.le
  have above (x : ℝ) (hx : S≤x) : Y+1≤(U 0).eval x := by
    have low := floor x (barrier x hx).2 0 (by simpa using dp.le) (.inl le_rfl)
    exact (barrier x hx).1.trans (by simpa only [U,spec] using low)
  have small := lim.abs.eventually_lt_const (by simpa using dp : |(0:ℝ)|<d)
  have uniform : ∀ᶠ i in l, (U (t i)).eval 0=0 ∧ Tendsto (U (t i)).eval atTop atTop ∧ ∀ z≥S, Y+1≤(U (t i)).eval z := by
    filter_upwards [small,kind] with i sm side
    refine ⟨by simp [U,spec,zero,zero_pow kp.ne'],?_,?_⟩
    · apply tendsto_atTop_mono' atTop _ big
      filter_upwards [eventually_ge_atTop B] with x hx
      simpa only [U,spec] using floor x hx _ sm.le side
    · intro x hx; simpa only [U,spec] using (barrier x hx).1.trans (floor x (barrier x hx).2 _ sm.le side)
  have regular (reg : RegularLevel P Y) := stable_regular_level (U:=U) lim (specialize_smooth F).continuous dcont (uz ▸ reg) (by rw [uz,zero]; exact yp.ne)
    (uniform.mono fun _ h z hz => (lt_add_one Y).trans_le (h.2.2 z hz))
  obtain ⟨r,_,cross,upper,inc⟩ := stable_positive_costs (U:=U) (g:=G) lim yp
    (zero_le_one.trans (one.trans (barrier S le_rfl).2)) zero_lt_one (specialize_smooth F) dcont
    (specialize_smooth F.derivative.divX).continuous gcont (by rw [uz]; exact first) (uz ▸ zero) (uz ▸ grow) above uniform
  have equal (i : ι) : U (t i)=Q i := spec (t i)
  have c := cross.mono fun i h => h.firstEntry_eq.symm ▸ h
  simp only [equal] at c regular
  rw [gz,uz] at upper inc
  refine ⟨regular,c,upper.congr' ?_,inc.congr' ?_⟩
  · filter_upwards [cross] with i h
    rw [upperCostAt,← equal,h.firstEntry_eq,gz]
  · exact .of_forall (fun i => by dsimp only; rw [gz,equal])

theorem power_positive_tests {ι : Type*} {l : Filter ι} {t : ι → ℝ} {P : ℝ[X]} {m k : ℕ}
    (deg : P.natDegree=m) (mp : 0 < m) (kp : 0<k) (cp : 0<P.leadingCoeff) (zero : P.eval 0=0)
    (lim : Tendsto t l (𝓝 0)) (kind : ∀ᶠ i in l, 0≤t i ∨ k ≤ m)
    {Y : ℝ} (yp : 0<Y) (reg : RegularLevel P Y) :
    let Q := fun i => addPower P k (t i)
    (∀ᶠ i in l, RegularLevel (Q i) Y ∧ FirstCrossing (Q i) 1 Y (firstEntry (Q i) Y)) ∧
    Tendsto (fun i => upperCostAt (Q i) (Q i).derivative.divX Y) l (𝓝 (upperCostAt P P.derivative.divX Y)) ∧
    Tendsto (fun i => incomingCost (Q i) (Q i).derivative.divX Y) l (𝓝 (incomingCost P P.derivative.divX Y)) := by
  have grow := P.tendsto_atTop_of_leadingCoeff_nonneg (natDegree_pos_iff_degree_pos.mp (deg ▸ mp)) cp.le
  obtain ⟨keep,cross,upper,inc⟩ := power_positive_at_crossing deg mp kp cp zero lim kind yp (reg.first zero grow yp)
  exact ⟨(keep reg).and cross,upper,inc⟩

/-- The same coefficient filter controls the improper integral at
every fixed negative depth. A common integrable power tail also covers
the case of an increase of degree. -/
theorem power_negative_test {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {t : ι → ℝ}
    {P : ℝ[X]} {m k : ℕ} (deg : P.natDegree=m) (hm : 2 < m) (cp : 0<P.leadingCoeff)
    (nonneg : ∀ z≥0, 0≤P.eval z) (lim : Tendsto t l (𝓝 0)) (kind : ∀ᶠ i in l, 0≤t i ∨ k ≤ m) {w : ℝ} (wp : 0<w) :
    Tendsto (fun i => radialMass (addPower P k (t i)).eval (-w)) l (𝓝 (radialMass P.eval (-w))) := by
  let f := fun u z : ℝ => z/((addPower P k u).eval z+w)
  let d := P.leadingCoeff/4
  have dp : 0<d := by dsimp [d]; positivity
  obtain ⟨B,one,floor⟩ := power_tail (k:=k) deg cp
  have exponent : 1-(m:ℝ)< -1 := by exact_mod_cast (by omega : (1:ℤ)-m < -1)
  have integ := halfLineIntegral_tendsto_of_power_tail (t:=t) lim f (fun z hz => by
    have nonzero : P.eval z+(0:ℝ)*z^k+w≠0 := by rw [zero_mul,add_zero]; linarith only [wp,nonneg z hz]
    unfold f; simp only [addPower_eval]
    have den : Continuous (fun p : ℝ×ℝ => P.eval p.2+p.1*p.2^k+w) := by fun_prop
    exact continuous_snd.continuousAt.div den.continuousAt nonzero)
    (fun u => measurable_id.div ((addPower P k u).continuous.measurable.add measurable_const))
    (K:=B) (c:=1/d) (zero_lt_one.trans_le one) exponent (by
      filter_upwards [kind,lim.abs.eventually_lt_const (by simpa using dp : |(0:ℝ)|<d)] with i side sm x hx
      let Q := addPower P k (t i)
      have pos := zero_lt_one.trans_le (one.trans hx)
      have low : d*x^m≤Q.eval x := floor x hx _ sm.le side
      have den : 0<d*x^m := mul_pos dp (pow_pos pos m)
      change |x/(Q.eval x+w)|≤(1/d)*x^(1-(m:ℝ))
      rw [abs_of_pos (div_pos pos (by linarith only [low,den,wp])),Real.rpow_sub pos,Real.rpow_one,Real.rpow_natCast]
      apply (div_le_div_of_nonneg_left pos.le den (by linarith only [low,wp] : d*x^m≤Q.eval x+w)).trans_eq
      ring)
  simpa only [f,radialMass,addPower_eval,zero_mul,add_zero,sub_neg_eq_add] using integ

end ClassicalLienard

