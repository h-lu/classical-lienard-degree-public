module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48FoldRisingFlight
public import SparseLienard.R48FoldAscendingShape
public import SparseLienard.RegularRisingVariation

public section

/-! First-order splitting of the full flight actions for a prescribed
rising right turn and the left turn at the very same launch. -/
noncomputable section
namespace SparseLienard.R48Fold
open Set Filter Polynomial
open scoped Topology
attribute [local irreducible] field lowerHit turnRadius normalized foldEpsilon sideAction jetPoly
set_option maxHeartbeats 1100000
set_option maxRecDepth 10000

theorem paired_ascent_action_rate {P : ℝ[X]} {d m : ℕ} (dvd : X^2∣P) (deg : P.natDegree=d)
    (cp : 0<P.leadingCoeff) (ed : Even d) (mm : 2 ≤ m) (md : m<d-1)
    (lo hi M : ℝ) {a η : ℝ} (ap : 0<a) (past : a<1) (tol : 0<η) :
    ∀ᶠ R : ℝ in atTop, ∀ w∈controlBox lo hi M,
      let F := normalized P d m R w
      let ε := foldEpsilon d R
      let g := (crestPoly d P.leadingCoeff).derivative.divX
      ∀ {h b c : ℝ} (S : HalfFlight (field F ε) 1 h b) (T : HalfFlight (field F ε) (-1) h c),
        turnRadius F ε 1 h=a → turnRadius F ε (-1) h≤1 →
        |ε*(sideAction S-sideAction T)*R-2*radialVariation g (oddJet P d w) a|<η := by
  by_contra no
  rw [eventually_atTop] at no
  dsimp only at no
  push Not at no
  choose R large w hw h b c S T rightTurn leftCut bad using fun n : ℕ => no (n:ℝ)
  let z := fun n => turnRadius (normalized P d m (R n) (w n)) (foldEpsilon d (R n)) (-1) (h n)
  have znn (i) : 0≤z i := by unfold z turnRadius; exact Real.sqrt_nonneg _
  obtain ⟨⟨w₀,x⟩,mem,φ,mono,conv⟩ := ((compact_controlBox lo hi M).prod isCompact_Icc).tendsto_subseq
    (x := fun n => (w n,z n)) (fun i => ⟨hw i,⟨znn i,leftCut i⟩⟩)
  have esc := (tendsto_atTop_mono large tendsto_natCast_atTop_atTop).comp mono.tendsto_atTop
  let ρ := fun n => R (φ n)
  let t := fun n => (ρ n)⁻¹
  let v := fun n => (t n,w (φ n))
  let E := crestPoly d P.leadingCoeff
  let g := E.derivative.divX
  let J := fun σ (u : ℝ × Controls) => jetPoly P d m σ u.1 u.2
  let Q := fun σ n => E+C (t n)*J σ (v n)
  let I := fun σ n x => slopeIntegral (Q σ n).derivative.divX (Q σ n).derivative.divX 0 x
  let ε := fun n => foldEpsilon d (ρ n)
  let U := fun w => radialVariation g (oddJet P d w) a
  have wc : Tendsto (fun n => w (φ n)) atTop (𝓝 w₀) := continuous_fst.continuousAt.tendsto.comp conv
  have xc : Tendsto (fun n => z (φ n)) atTop (𝓝 x) := continuous_snd.continuousAt.tendsto.comp conv
  have tl : Tendsto t atTop (𝓝 0) := tendsto_inv_atTop_zero.comp esc
  have tn := esc.eventually ((eventually_gt_atTop (0:ℝ)).mono fun _ p => (inv_pos.mpr p).ne')
  have vl : Tendsto v atTop (𝓝 (0,w₀)) := tl.prodMk_nhds wc
  have er (η : ℝ) (pos : 0<η) := esc.eventually (rising_flight_tracking dvd deg cp ed mm md lo hi M 1 (.inl rfl) pos)
  have el (η : ℝ) (pos : 0<η) := esc.eventually (rising_flight_tracking dvd deg cp ed mm md lo hi M (-1) (.inr rfl) pos)
  have track {f : ℕ → ℝ} (small : ∀ δ>0, ∀ᶠ n in atTop, |f n|<δ) : Tendsto f atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    simpa only [Real.dist_eq,sub_zero] using small
  have rh : Tendsto (fun i => (h (φ i)-(Q 1 i).eval a)*ρ i) atTop (𝓝 0) := by
    apply track; intro δ pos
    filter_upwards [er δ pos] with i good
    simpa only [Function.comp_apply,rightTurn (φ i),Q,radial,E,J,v,t,ρ,I,ε] using (good _ (hw _) (S (φ i)) ((rightTurn _).trans_le past.le)).1
  have lh : Tendsto (fun i => (h (φ i)-(Q (-1) i).eval (z (φ i)))*ρ i) atTop (𝓝 0) := by
    apply track; intro δ pos
    filter_upwards [el δ pos] with i good
    exact (good _ (hw _) (T (φ i)) (leftCut _)).1
  have rs : Tendsto (fun i => (ε i*sideAction (S (φ i))-I 1 i a)*ρ i) atTop (𝓝 0) := by
    apply track; intro δ pos
    filter_upwards [er δ pos] with i good
    simpa only [Function.comp_apply,rightTurn (φ i),Q,radial,E,J,v,t,ρ,I,ε] using (good _ (hw _) (S (φ i)) ((rightTurn _).trans_le past.le)).2
  have ls : Tendsto (fun i => (ε i*sideAction (T (φ i))-I (-1) i (z (φ i)))*ρ i) atTop (𝓝 0) := by
    apply track; intro δ pos
    filter_upwards [el δ pos] with i good
    exact (good _ (hw _) (T (φ i)) (leftCut _)).2
  have levelDiff : Tendsto (fun i => ((Q (-1) i).eval (z (φ i))-(Q 1 i).eval a)/t i) atTop (𝓝 0) := by
    simpa only [t,div_inv_eq_mul,sub_mul,Pi.sub_apply,sub_sub_sub_cancel_left,sub_self] using rh.sub lh
  have js (σ) := smooth_jetPoly P d m σ
  have rhs : Tendsto (fun i => ((Q 1 i).eval a-E.eval a)/t i) atTop (𝓝 ((J 1 (0,w₀)).eval a)) := by
    apply ((js 1).eval.continuous.continuousAt.tendsto.comp (vl.prodMk_nhds (tendsto_const_nhds (x := a)))).congr'
    filter_upwards [tn] with i nz
    change t i≠0 at nz
    change (J 1 (v i)).eval a=((Q 1 i).eval a-E.eval a)/t i
    simp only [Q,eval_add,eval_C_mul,add_sub_cancel_left]; field_simp [nz]
  have lhs : Tendsto (fun i => ((Q (-1) i).eval (z (φ i))-E.eval a)/t i) atTop (𝓝 ((J 1 (0,w₀)).eval a)) := by
    have sum := levelDiff.add rhs
    rw [zero_add] at sum
    apply sum.congr
    intro i; ring
  have value := (E.continuous.continuousAt.tendsto.comp xc).add
    (tl.mul ((js (-1)).eval.continuous.continuousAt.tendsto.comp (vl.prodMk_nhds xc)))
  have eq : E.eval x=E.eval a := by
    have same := (tl.mul lhs).add (tendsto_const_nhds (x := E.eval a))
    rw [zero_mul,zero_add] at same
    have val : Tendsto (fun i => (Q (-1) i).eval (z (φ i))) atTop (𝓝 (E.eval a)) := same.congr' (by
      filter_upwards [tn] with i nz
      change t i≠0 at nz
      rw [mul_div_cancel₀ _ nz]; ring)
    apply tendsto_nhds_unique _ val
    simpa only [Q,eval_add,eval_C_mul,Function.comp_apply,zero_mul,add_zero] using value
  have rise : StrictMonoOn E.eval (Icc 0 1) := by simpa only [E,crestPoly_eval] using crest_rises (by omega : 1≤d) cp
  have same := rise.injOn mem.2 ⟨ap.le,past.le⟩ eq
  change x=a at same
  subst x
  have baseSlope (y : ℝ) : E.derivative.eval y=y*g.eval y := by
    have vanish : E.derivative.eval 0=0 := by simp [E,crest_derivative (by omega : 1≤d),show d-1≠0 by omega]
    dsimp only [g]
    rw [divX_eval_sub_axis,vanish,sub_zero]
  have regular : E.derivative.eval a≠0 := by
    rw [show E=crestPoly d P.leadingCoeff from rfl,crest_derivative (by omega : 1≤d)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero cp.ne' (by exact_mod_cast (show d≠0 by omega))) (pow_pos ap _).ne')
      (sub_ne_zero.mpr (pow_lt_one₀ ap.le past (by decide : 8≠0)).ne')
  have axis : g.eval 0=0 := by simp [g,E,crest_slope_poly (by omega : 2≤d),show d-2≠0 by omega]
  have factor (σ : ℝ) (side : σ=1 ∨ σ= -1) (y : ℝ) :
      (J σ (0,w₀)).derivative.eval y=y*(J σ (0,w₀)).derivative.divX.eval y := by
    have dv : X^2∣oddJet P d w₀ := dvd_add (dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow X (by omega)) _)
      (dvd_mul_of_dvd_right (pow_dvd_pow X (by omega)) _)) (dvd_mul_of_dvd_right (pow_dvd_pow X (by omega)) _)
    have vanish := ((double_zero_iff _).mp (dvd_mul_of_dvd_right dv (C σ))).2
    dsimp only [J]
    rw [signed_jetPoly deg ed md w₀ side,divX_eval_sub_axis,vanish,sub_zero]
  have vr := regular_rising_variation (js 1) baseSlope vl tl tn (tendsto_const_nhds (x := a)) regular (factor 1 (.inl rfl)) axis rhs
  have vm := regular_rising_variation (js (-1)) baseSlope vl tl tn xc regular (factor (-1) (.inr rfl)) axis lhs
  have diff := ((vr.sub vm).add rs).sub ls
  have target : Tendsto (fun i => ε i*(sideAction (S (φ i))-sideAction (T (φ i)))*ρ i) atTop (𝓝 (2*U w₀)) := by
    convert diff.congr _ using 2
    · dsimp only [J,U] at *
      rw [signed_jetPoly deg ed md w₀ (.inl rfl),signed_jetPoly deg ed md w₀ (.inr rfl),radialVariation_C_right,radialVariation_C_right]
      ring
    · intro i
      dsimp only [I,Q,v,t,J,Function.comp_apply,Pi.add_apply,Pi.sub_apply]
      rw [div_inv_eq_mul,div_inv_eq_mul]; ring
  have uc : Continuous U := by
    simp only [U,oddJet,radialVariation_add_right,radialVariation_C_right]; fun_prop
  have final := target.sub ((uc.continuousAt.tendsto.comp wc).const_mul 2)
  rw [sub_self] at final
  obtain ⟨i,good⟩ := (Metric.tendsto_nhds.mp final η tol).exists
  exact (bad (φ i)).not_gt (by simpa only [Real.dist_eq,sub_zero,U,ρ,ε,Function.comp_apply] using good)

end SparseLienard.R48Fold
