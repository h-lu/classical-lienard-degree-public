module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.CoreCapture
public import SparseLienard.CappedAction
import all ClassicalLienard.CoreCapture
import all ClassicalLienard.QuadraticCore

public section

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard Hilbert16Target
open scoped Topology
open private core_tilt_bound from ClassicalLienard.CoreCapture
open private selectedCurve normalized_graph core_normalization from ClassicalLienard.QuadraticCore

private theorem suffixMin_compare {q g : ℝ → ℝ} (qc : Continuous q) (gc : Continuous g)
    {a R e : ℝ} (ar : a≤R) (close : ∀ x∈Icc a R, |q x-g x|≤e) :
    |suffixMin q R a-suffixMin g R a|≤e := by
  obtain ⟨u,hu,eq,least⟩ := suffixMin_attained ar qc.continuousOn
  obtain ⟨v,hv,eg,small⟩ := suffixMin_attained ar gc.continuousOn
  rw [← eq,← eg]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp (close u hu)).1,small u hu],
    by linarith only [(abs_le.mp (close v hv)).2,least v hv]⟩

/-- On every inward portion, including every intervening fold passage, the
ordinate follows the running minimum of the original, untilted profile.
Here r and R are the current and turning radii in normalized coordinates. -/
theorem core_inward_envelope {P : ℝ[X]} (zero : P.eval 0=0) {η L a σ h b t T : ℝ}
    (ep : 0<η) (lp : 0<L) (rot : a∈Icc (-1:ℝ) 0) (side : σ=1 ∨ σ= -1)
    (F : HalfFlight (field (quadraticCore P η L a) 1) σ h b) (ti : T∈Ioo 0 F.time)
    (turn : F.path T 1=(quadraticCore P η L a).eval (F.path T 0)) (inside : t∈Icc T F.time) :
    let r := σ*F.path t 0/L
    let R := σ*F.path T 0/L
    |F.path t 1/verticalScale η L-suffixMin (fun x => P.eval (σ*x)) R r|≤2*(η/L)*R := by
  intro r R
  let S := verticalScale η L
  let ρ := η/L
  let q := fun x => P.eval (σ*x)
  let Q := fun x => (tilt P (a*ρ)).eval (σ*x)
  have qc : Continuous q := P.continuous.comp (continuous_const.mul continuous_id)
  have Qc : Continuous Q := (tilt P (a*ρ)).continuous.comp (continuous_const.mul continuous_id)
  have sz : 0<S := div_pos (sq_pos_of_pos lp) ep
  have ratio : L/S=ρ := by dsimp [ρ,S,verticalScale]; field_simp
  have rp : 0≤r := by
    apply div_nonneg _ lp.le
    rcases inside.2.eq_or_lt with e|h
    · simp [e,F.finish]
    · exact (F.side t ⟨ti.1.trans_le inside.1,h⟩).le
  have Rpos : 0<R := div_pos (F.side _ ti) lp
  have unit : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
  obtain ⟨z,hz,least,low,sq⟩ := F.inward_suffix zero_lt_one unit (by simp [core_eval,zero]) ti turn inside
  let v := z/L
  have iv : v∈Icc r R := ⟨div_le_div_of_nonneg_right hz.1 lp.le,div_le_div_of_nonneg_right hz.2 lp.le⟩
  have val (x : ℝ) : (quadraticCore P η L a).eval (σ*x)=S*Q (x/L) := by
    rw [← core_normalization P ep lp a,eval_rescaled,mul_div_assoc]
  have minQ : Q v=suffixMin Q R r := by
    obtain ⟨u,iu,ev,mu⟩ := suffixMin_attained (iv.1.trans iv.2) Qc.continuousOn
    rw [← ev]
    refine le_antisymm ?_ (mu v iv)
    have vv := least (u*L) ⟨(div_le_iff₀ lp).mp iu.1,(le_div_iff₀ lp).mp iu.2⟩
    dsimp only at vv
    rw [val,val,mul_div_cancel_right₀ _ lp.ne'] at vv
    exact le_of_mul_le_mul_left vv sz
  change 0≤(quadraticCore P η L a).eval (σ*z)-F.path t 1 at low
  change ((quadraticCore P η L a).eval (σ*z)-F.path t 1)^2≤1*((σ*F.path T 0)^2-(σ*F.path t 0)^2) at sq
  have bound : (quadraticCore P η L a).eval (σ*z)-F.path t 1≤σ*F.path T 0 :=
    (sq_le_sq₀ low (F.side _ ti).le).mp (by nlinarith only [sq,sq_nonneg (σ*F.path t 0)])
  rw [val] at low bound
  have rad : (σ*F.path T 0)/S=ρ*R := by dsimp [R]; rw [← ratio]; field_simp
  have small : |F.path t 1/S-suffixMin Q R r|≤ρ*R := by
    rw [← minQ,← rad,abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ sz).mpr (by linarith only [low] : F.path t 1≤Q v*S))),neg_sub]
    rw [le_div_iff₀ sz,sub_mul,div_mul_cancel₀ _ sz.ne']
    linarith only [bound]
  have cmp := suffixMin_compare Qc qc (iv.1.trans iv.2) (e:=ρ*R) (fun x hx =>
    (core_tilt_bound P (div_pos ep lp).le rot side (rp.trans hx.1)).trans (mul_le_mul_of_nonneg_left hx.2 (div_pos ep lp).le))
  calc
    _ ≤ |F.path t 1/S-suffixMin Q R r|+|suffixMin Q R r-suffixMin q R r| := abs_sub_le .. 
    _ ≤ ρ*R+ρ*R := add_le_add small cmp
    _ = _ := by ring

/-- Normalized ordinate of the prescribed-height incoming curve. -/
def coreRadialIncoming (P : ℝ[X]) (η σ Y : ℝ) (p : CoreParameter) :=
  selectedCurve (tilt P ((p.2:ℝ)*(η/p.1))) (strength η p.1) σ Y

theorem core_radial_physical {P : ℝ[X]} (zero : P.eval 0=0) (slope : P.derivative.eval 0=0)
    (deg : 2<P.natDegree) (even : Even P.natDegree) (top : 0<P.leadingCoeff)
    {η σ : ℝ} (ep : 0<η) (side : σ=1 ∨ σ= -1) (p : CoreParameter) (lp : 0<p.1) (Y : ℝ) :
    let S := verticalScale η p.1
    let y := coreRadialIncoming P η σ Y p
    IncomingGraph (fun x => (quadraticCore P η p.1 p.2).eval (σ*x)) 1 (S*Y) (fun x => S*y (x/p.1)) ∧
      S*y 0= -coreIncoming P η p.1 p.2 σ Y := by
  intro S y
  have sp : 0<S := div_pos (sq_pos_of_pos lp) ep
  have eq : (η/p.1)^2*(S/p.1)^2=1 := by dsimp [S,verticalScale]; field_simp
  have G := normalized_graph zero slope deg even top (div_pos ep lp) p.2.2 side Y
  have physical := G.rescale lp sp
  simp only [eq] at physical
  constructor
  · rw [← core_normalization P ep lp p.2]
    simpa only [S,y,coreRadialIncoming,strength,eval_rescaled,mul_div_assoc] using physical
  · simp [S,y,coreRadialIncoming,coreIncoming]

private theorem high_cut {P : ℝ[X]} (deg : 2<P.natDegree) (even : Even P.natDegree) (top : 0<P.leadingCoeff)
    {σ : ℝ} (side : σ=1 ∨ σ= -1) (Y A : ℝ) :
    let c := P.leadingCoeff/2
    ∃ R, 0<R ∧ A≤R ∧ 2*|Y|≤c*R^(P.natDegree:ℝ) ∧
      ∀ x≥R, c*x^(P.natDegree:ℝ)≤P.eval (σ*x)-x := by
  let Q := tilt P (-σ)
  have degree : Q.natDegree=P.natDegree := tilt_degree (by omega) _
  have lead : Q.leadingCoeff=P.leadingCoeff := by
    change (tilt P (-σ)).coeff Q.natDegree=_; rw [degree,tilt_coeff (by omega),coeff_natDegree]
  have cap := even_polynomial_tail (P:=Q) degree even (lead ▸ top) side
  obtain ⟨K,later⟩ := cap
  rw [lead] at later
  have grow := (tendsto_rpow_atTop (by exact_mod_cast (by omega : 0<P.natDegree)) : Tendsto (fun r : ℝ => r^(P.natDegree:ℝ)) atTop atTop).const_mul_atTop (half_pos top)
  obtain ⟨R,tall,rp,ab,kR⟩ := ((grow.eventually_ge_atTop (2*|Y|)).and
    ((eventually_gt_atTop (0:ℝ)).and ((eventually_ge_atTop A).and (eventually_ge_atTop K)))).exists
  refine ⟨R,rp,ab,tall,fun x hx => ?_⟩
  have h := later x (kR.trans hx)
  rcases side with rfl|rfl <;> simpa [Q,tilt,sub_eq_add_neg] using h

/-- The ordinates along the actual incoming ray converge uniformly on
each compact radial interval to the height-capped running minimum.
All linear coefficients in the prescribed closed interval are included. -/
theorem core_incoming_envelope {P : ℝ[X]} (zero : P.eval 0=0) (slope : P.derivative.eval 0=0)
    (deg : 2<P.natDegree) (even : Even P.natDegree) (top : 0<P.leadingCoeff)
    {η σ : ℝ} (ep : 0<η) (side : σ=1 ∨ σ= -1) (Y A : ℝ) :
    TendstoUniformlyOn (coreRadialIncoming P η σ Y)
      (cappedTailMinimum (fun x => P.eval (σ*x)) Y) coreFilter (Icc 0 A) := by
  let d : ℝ := P.natDegree
  let c := P.leadingCoeff/2
  let q := fun x => P.eval (σ*x)
  have qc : Continuous q := P.continuous.comp (continuous_const.mul continuous_id)
  have cp : 0<c := half_pos top
  have hd : 2<d := by dsimp [d]; exact_mod_cast deg
  obtain ⟨R,rp,AR,tall,tail⟩ := high_cut deg even top side Y A
  change 2*|Y|≤c*R^d at tall
  change ∀ x≥R, c*x^d≤q x-x at tail
  have tallY : Y≤c*R^d := by linarith only [le_abs_self Y,abs_nonneg Y,tall]
  have outside (x : ℝ) (hx : R≤x) : Y≤q x := by
    have inc := Real.rpow_le_rpow rp.le hx (by linarith only [hd] : 0≤d)
    have lower := tail x hx
    linarith only [tallY,mul_le_mul_of_nonneg_left inc cp.le,lower,rp.le.trans hx]
  have equal (z : ℝ) (hz : z∈Icc 0 A) : cappedTailMinimum q Y z=min Y (suffixMin q R z) := by
    exact cappedTailMinimum_eq_finite (hz.2.trans AR) qc.continuousOn outside
  have sc : Tendsto (fun p : CoreParameter => p.1) coreFilter atTop := tendsto_comap
  let ρ := fun p : CoreParameter => η/p.1
  have small : Tendsto ρ coreFilter (𝓝 0) := tendsto_const_nhds.div_atTop sc
  let B := fun p : CoreParameter => inwardTailBound ((ρ p)^2) c d R
  have B0 : Tendsto B coreFilter (𝓝 0) := by
    simpa only [B,inwardTailBound,zero_pow (by decide : 2≠0),mul_zero,zero_div,zero_mul]
      using ((((small.pow 2).const_mul 2).div_const (c*(d-2))).mul_const (R^(2-d)))
  have error : Tendsto (fun p => 2*(ρ p*R)+B p) coreFilter (𝓝 0) := by simpa using ((small.mul_const R).const_mul 2).add B0
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ dp
  filter_upwards [sc.eventually (eventually_gt_atTop (0:ℝ)),small.eventually_lt_const zero_lt_one,error.eventually_lt_const dp] with p lp one err z hz
  have hp : 0<ρ p := div_pos ep lp
  let Q := fun x => (tilt P ((p.2:ℝ)*ρ p)).eval (σ*x)
  let y := coreRadialIncoming P η σ Y p
  have G : IncomingGraph Q ((ρ p)^2) Y y := normalized_graph zero slope deg even top hp p.2.2 side Y
  have Qc : Continuous Q := (tilt P ((p.2:ℝ)*ρ p)).continuous.comp (continuous_const.mul continuous_id)
  have tailQ (x : ℝ) (hx : R≤x) : c*x^d≤Q x := by
    have xp := rp.le.trans hx
    have dif := (abs_le.mp (core_tilt_bound P hp.le p.2.2 side xp)).1
    change -(ρ p*x)≤Q x-q x at dif
    have cut := tail x hx
    have shrink : ρ p*x≤x := by simpa only [one_mul] using mul_le_mul_of_nonneg_right one.le xp
    linarith only [dif,cut,shrink]
  have cost := G.tail_height (sq_nonneg _) cp hd rp (le_abs_self Y) tall tailQ
  have zz : z≤R := hz.2.trans AR
  have cut := (G.graph.mono (show Icc z R⊆Ici 0 from fun x hx => hz.1.trans hx.1)).capped_suffix Qc.continuousOn (sq_nonneg _) hz.1 zz
  have loss : |y z-min (y R) (suffixMin Q R z)|≤ρ p*R := by
    rw [abs_of_nonpos (by linarith only [cut.1]),neg_sub]
    apply (sq_le_sq₀ cut.1 (mul_nonneg hp.le rp.le)).mp
    nlinarith only [cut.2,mul_nonneg (sq_nonneg (ρ p)) (sq_nonneg z),sq_nonneg (ρ p*R)]
  have close := suffixMin_compare Qc qc zz (e:=ρ p*R) (fun x hx =>
    (core_tilt_bound P hp.le p.2.2 side (hz.1.trans hx.1)).trans (mul_le_mul_of_nonneg_left hx.2 hp.le))
  have Bpos := inwardTailBound_nonneg (sq_nonneg (ρ p)) cp hd rp.le
  have caps := abs_min_sub_min_le_max (y R) (suffixMin Q R z) Y (suffixMin q R z)
  have total : |y z-cappedTailMinimum q Y z| ≤2*(ρ p*R)+B p := by
    rw [equal z hz]
    apply (abs_sub_le (y z) (min (y R) (suffixMin Q R z)) _).trans
    have ht : |y R-Y|≤B p := by rw [abs_sub_comm,abs_of_nonneg cost.1]; exact cost.2
    have mx : max |y R-Y| |suffixMin Q R z-suffixMin q R z| ≤ B p+ρ p*R :=
      max_le (ht.trans (le_add_of_nonneg_right (mul_nonneg hp.le rp.le))) (close.trans (le_add_of_nonneg_left Bpos))
    linarith only [loss,caps.trans mx]
  rw [Real.dist_eq,abs_sub_comm]
  exact total.trans_lt err

end ClassicalLienard

