module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.UpperDeficitTransport
public import SparseLienard.ReferenceActionComparison

@[expose] public section

/-! A quantitative common-reference deficit ratio on a regular descent.
All constants are independent of the two turning coordinates and of ε. -/
noncomputable section
namespace SparseLienard
open Set MeasureTheory Polynomial

/-- Bounds on the profile in the potential coordinate. The pole in the
upper graph equation is at the later physical turn B. -/
structure DescentControl (φ ν : ℝ → ℝ) (a B M N M₁ : ℝ) : Prop where
  profile : ContinuousOn φ (Icc 0 B)
  derivative : ∀ x∈Ioo 0 B, HasDerivAt φ (-ν x) x
  bounded : ∀ x∈Icc 0 B, |ν x|≤M
  falling : ∀ x∈Ioo a B, N≤ν x
  continuous : ContinuousOn ν (Icc a B)
  smooth : ∀ x∈Ioo a B, DifferentiableAt ℝ ν x
  curvature : ∀ x∈Ioo a B, |deriv ν x|≤M₁

def upperDeficit (k h : ℝ) := (k^2-h^2)/2

def ratioError (M N M₁ length low high : ℝ) : ℝ :=
  let c := 1/(2*(M+1))
  let U := 1/N
  2*(|Real.log c|+|Real.log U|+|Real.log low|+|Real.log high|+U/c)+
    M₁*U*length+2*(|Real.log c|+|Real.log U|+M*U)

private theorem log_launch_correction {φ ε B T k h} (A : UpperTurnGraph φ ε B k)
    (D : UpperTurnGraph φ ε T h) (ep : 0<ε) (early : T<B) (fc : ContinuousOn φ (Icc 0 B))
    {c U low high : ℝ} (cp : 0<c) (lp : 0<low) (hk : k∈Icc low high) (hh : h∈Icc low high)
    (floor : ∀ x∈Icc 0 T, c*ε≤A.gap x) (ceil : A.gap T≤U*ε) {J : ℝ → ℝ}
    (jc : Continuous J) (jet : ∀ x∈Ioo 0 T, HasDerivAt J (ε/A.gap x^2) x) :
    0<upperDeficit k h ∧
      |Real.log (upperDeficit k h/ε)+J T-J 0|≤
        |Real.log c|+|Real.log U|+|Real.log low|+|Real.log high|+U/c := by
  have hlt := A.later_above D early fc 0 (left_mem_Icc.mpr D.positive.le)
  rw [D.launch,A.launch] at hlt
  let avg := (k+h)/2
  have av : avg∈Icc low high := ⟨by dsimp [avg]; linarith only [hk.1,hh.1],
    by dsimp [avg]; linarith only [hk.2,hh.2]⟩
  have avp := lp.trans_le av.1
  have fac : upperDeficit k h=(k-h)*avg := by unfold upperDeficit avg; ring
  have positive := mul_pos (sub_pos.mpr hlt) avp
  refine ⟨fac ▸ positive,?_⟩
  have inc := A.corrected_increment D ep early fc cp floor jc.continuousOn jet
  dsimp only at inc
  rw [A.launch,D.launch,D.turn] at inc
  change 0≤Real.log (A.gap T)-Real.log (k-h)-(J T-J 0) ∧
    Real.log (A.gap T)-Real.log (k-h)-(J T-J 0)≤A.gap T/(c*ε) at inc
  have lo := floor T (right_mem_Icc.mpr D.positive.le)
  have gp := (mul_pos cp ep).trans_le lo
  have g := abs_log_of_bounds cp ((le_div_iff₀ ep).mpr lo) ((div_le_iff₀ ep).mpr ceil)
  have avlog := abs_log_of_bounds lp av.1 av.2
  have bounded : A.gap T/(c*ε)≤U/c := by
    rw [div_le_div_iff₀ (mul_pos cp ep) cp]
    linarith only [mul_le_mul_of_nonneg_right ceil cp.le]
  rw [fac,Real.log_div positive.ne' ep.ne',Real.log_mul (sub_pos.mpr hlt).ne' avp.ne']
  rw [Real.log_div gp.ne' ep.ne'] at g
  apply abs_le.mpr
  constructor <;> linarith only [inc.1,inc.2,bounded,(abs_le.mp g).1,(abs_le.mp g).2,
    (abs_le.mp avlog).1,(abs_le.mp avlog).2, div_nonneg gp.le (mul_pos cp ep).le]

/-- The bound concerns the unscaled logarithm and allows either order
of the two earlier turns, including coincidence. -/
theorem UpperTurnGraph.log_deficit_ratio {φ ν : ℝ → ℝ} {ε a b B T T₀ k h h₀ M N M₁ length low high : ℝ}
    (A : UpperTurnGraph φ ε B k) (D : UpperTurnGraph φ ε T h) (D₀ : UpperTurnGraph φ ε T₀ h₀)
    (reg : DescentControl φ ν a B M N M₁) (ep : 0<ε) (ap : 0≤a) (room : ε≤B-b)
    (mp : 0≤M) (np : 0<N) (m₁p : 0≤M₁) (width : b-a≤length)
    (ht : T∈Icc a b) (ht₀ : T₀∈Icc a b) (lp : 0<low)
    (hk : k∈Icc low high) (hh : h∈Icc low high) (hh₀ : h₀∈Icc low high) :
    |Real.log (upperDeficit k h/upperDeficit k h₀)+(∫ x in T₀..T, ν x^2)/ε|≤
      ratioError M N M₁ length low high := by
  let c := 1/(2*(M+1))
  let U := 1/N
  have cp : 0<c := by dsimp [c]; positivity
  have up : 0<U := one_div_pos.mpr np
  have c1 : c≤1 := by dsimp only [c]; rw [div_le_iff₀ (by positivity)]; linarith only [mp]
  have slow : 2*M*c≤1 := by dsimp only [c]; field_simp; linarith
  have before : b<B := by linarith only [room,ep]
  have ab := ht.1.trans ht.2
  have bp := ap.trans ab
  have floor (x : ℝ) (hx : x∈Icc 0 b) : c*ε≤A.gap x := by
    apply A.gap_lower ep reg.profile hx.1 (hx.2.trans_lt before)
      (fun u hu => reg.derivative u ⟨hx.1.trans_lt hu.1,hu.2⟩)
      (fun u hu => (le_abs_self _).trans (reg.bounded u ⟨hx.1.trans hu.1.le,hu.2.le⟩)) mp cp slow
    have sq : c^2≤1 := by simpa using pow_le_pow_left₀ cp.le c1 2
    linarith only [mul_le_mul_of_nonneg_right sq ep.le,room,hx.2]
  have ceiling (x : ℝ) (hx : x∈Icc a b) : A.gap x≤U*ε := by
    have bound := A.gap_upper ep reg.profile ⟨ap.trans hx.1,(hx.2.trans_lt before).le⟩ np
      (fun u hu => reg.derivative u ⟨(ap.trans hx.1).trans_lt hu.1,hu.2⟩)
      (fun u hu => reg.falling u ⟨hx.1.trans_lt hu.1,hu.2⟩)
    convert bound using 1; dsimp only [U]; ring
  have gc := (A.gap_continuous reg.profile).mono (show Icc 0 b⊆Icc 0 B from Icc_subset_Icc_right before.le)
  obtain ⟨J,jc,jet⟩ := interval_primitive (f := fun x => ε/A.gap x^2) bp
    (continuousOn_const.div (gc.pow 2) (fun x hx => pow_ne_zero 2 (A.gap_pos ⟨hx.1,hx.2.trans_lt before⟩).ne'))
  have atTurn {t v : ℝ} (F : UpperTurnGraph φ ε t v) (loc : t∈Icc a b) (hv : v∈Icc low high) :=
    log_launch_correction A F ep (loc.2.trans_lt before) reg.profile cp lp hk hv
      (fun x hx => floor x ⟨hx.1,hx.2.trans loc.2⟩) (ceiling t loc) jc
      (fun x hx => jet x ⟨hx.1.le,hx.2.le.trans loc.2⟩)
  obtain ⟨dt,atT⟩ := atTurn D ht hh
  obtain ⟨d₀,atT₀⟩ := atTurn D₀ ht₀ hh₀
  let E := M₁*U*length+2*(|Real.log c|+|Real.log U|+M*U)
  have ordered {x y : ℝ} (hx : x∈Icc a b) (hy : y∈Icc a b) (xy : x≤y) :
      |J y-J x-(∫ u in x..y, ν u^2)/ε|≤E := by
    have loc {u} (hu : u∈Icc x y) : u∈Icc a b := ⟨hx.1.trans hu.1,hu.2.trans hy.2⟩
    have inner {u} (hu : u∈Ioo x y) : u∈Ioo a B := ⟨hx.1.trans_lt hu.1,(hu.2.trans_le hy.2).trans before⟩
    have bound := A.reference_action_error ep reg.profile xy (ap.trans hx.1) (hy.2.trans_lt before) cp
      (reg.continuous.mono (Icc_subset_Icc hx.1 (hy.2.trans before.le)))
      (fun u hu => reg.derivative u ⟨ap.trans_lt (inner hu).1,(inner hu).2⟩)
      (fun u hu => (reg.smooth u (inner hu)).hasDerivAt)
      (fun u hu => reg.bounded u ⟨ap.trans (loc hu).1,(loc hu).2.trans before.le⟩)
      (fun u hu => reg.curvature u (inner hu))
      (fun u hu => floor u ⟨ap.trans (loc hu).1,(loc hu).2⟩) (fun u hu => ceiling u (loc hu))
      jc (fun u hu => jet u ⟨(ap.trans hx.1).trans hu.1.le,hu.2.le.trans hy.2⟩)
    exact bound.trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (show y-x≤length by linarith only [hx.1,hy.2,width]) (mul_nonneg m₁p up.le)) _)
  have action : |J T-J T₀-(∫ u in T₀..T, ν u^2)/ε|≤E := by
    rcases le_total T₀ T with hle|hle
    · exact ordered ht₀ ht hle
    · rw [intervalIntegral.integral_symm T T₀,show J T-J T₀- -(∫ u in T..T₀, ν u^2)/ε=
          -(J T₀-J T-(∫ u in T..T₀, ν u^2)/ε) by ring,abs_neg]
      exact ordered ht ht₀ hle
  rw [Real.log_div dt.ne' d₀.ne']
  rw [Real.log_div dt.ne' ep.ne'] at atT
  rw [Real.log_div d₀.ne' ep.ne'] at atT₀
  change _≤2*(|Real.log c|+|Real.log U|+|Real.log low|+|Real.log high|+U/c)+
      M₁*U*length+2*(|Real.log c|+|Real.log U|+M*U)
  dsimp only [E] at action
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp action).1,(abs_le.mp action).2,
    (abs_le.mp atT).1,(abs_le.mp atT).2,(abs_le.mp atT₀).1,(abs_le.mp atT₀).2]

/-- Lemma 5.2 for three actual half-flights of one polynomial on the
same side, with the squared upper hits in the paper's coordinate. -/
theorem HalfFlight.log_deficit_ratio {P : ℝ[X]} {ε σ k h h₀ q v v₀ : ℝ}
    (A : HalfFlight (field P ε) σ k q) (D : HalfFlight (field P ε) σ h v)
    (D₀ : HalfFlight (field P ε) σ h₀ v₀) (ep : 0<ε) (unit : σ*σ=1) (zero : P.eval 0=0)
    {φ ν : ℝ → ℝ} (profile : ∀ r : ℝ, 0≤r → φ (r^2/2)=P.eval (σ*r))
    {a b M N M₁ length low high : ℝ} (reg : DescentControl φ ν a (turnPotential P ε σ k) M N M₁)
    (ap : 0≤a) (room : ε≤turnPotential P ε σ k-b) (mp : 0≤M) (np : 0<N) (m₁p : 0≤M₁)
    (width : b-a≤length) (ht : turnPotential P ε σ h∈Icc a b) (ht₀ : turnPotential P ε σ h₀∈Icc a b)
    (lp : 0<low) (hk : k∈Icc low high) (hh : h∈Icc low high) (hh₀ : h₀∈Icc low high) :
    |Real.log (upperDeficit k h/upperDeficit k h₀)+
      (∫ x in turnPotential P ε σ h₀..turnPotential P ε σ h, ν x^2)/ε|≤ratioError M N M₁ length low high := by
  obtain ⟨G,_⟩ := A.upper_turn_graph ep unit zero profile
  obtain ⟨F,_⟩ := D.upper_turn_graph ep unit zero profile
  obtain ⟨F₀,_⟩ := D₀.upper_turn_graph ep unit zero profile
  exact G.log_deficit_ratio F F₀ reg ep ap room mp np m₁p width ht ht₀ lp hk hh hh₀

end SparseLienard
