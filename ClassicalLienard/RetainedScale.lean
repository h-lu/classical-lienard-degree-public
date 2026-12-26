module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.InsertedLists
public import SparseLienard.ScaledRadialAction

public section

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard MeasureTheory
open scoped Topology
open Octic (largestEntry)

private theorem suffix_dilation {Q P : ℝ[X]} {R H a b : ℝ} (rp : 0<R) (hp : 0<H) (ab : a≤b)
    (profile : ∀ x, Q.eval (R*x)=H*P.eval x) :
    suffixMin Q.eval (R*b) (R*a)=H*suffixMin P.eval b a := by
  obtain ⟨x,ix,eq,least⟩ := suffixMin_attained ab P.continuous.continuousOn
  obtain ⟨y,iy,atY,small⟩ := suffixMin_attained (mul_le_mul_of_nonneg_left ab rp.le) Q.continuous.continuousOn
  have bounds : y/R∈Icc a b := ⟨(le_div_iff₀ rp).mpr (by linarith only [iy.1]),(div_le_iff₀ rp).mpr (by linarith only [iy.2])⟩
  have scale : R*(y/R)=y := by field_simp
  rw [← atY,← eq]
  apply le_antisymm
  · exact (small (R*x) ⟨mul_le_mul_of_nonneg_left ix.1 rp.le,mul_le_mul_of_nonneg_left ix.2 rp.le⟩).trans_eq (profile x)
  · exact (mul_le_mul_of_nonneg_left (least (y/R) bounds) hp.le).trans_eq ((profile _).symm.trans (congrArg Q.eval scale))

/-- Both the running minimum and the Stieltjes weight are transformed
exactly. In particular all inner jump deletions are included. -/
theorem capped_cost_dilation {Q P : ℝ[X]} {R H : ℝ} (rp : 0<R) (hp : 0<H)
    (profile : ∀ x, Q.eval (R*x)=H*P.eval x) {A : ℝ} (ap : 0≤A) (Y : ℝ) :
    cappedInwardAction Q.eval Q.derivative.divX (H*Y) (R*A)=
      (H^2/R^2)*cappedInwardAction P.eval P.derivative.divX Y A := by
  let g := Q.derivative.divX
  let k := P.derivative.divX
  let m := fun x => min (H*Y) (suffixMin Q.eval (R*A) x)
  let n := fun x => min Y (suffixMin P.eval A x)
  have w : ∀ x, g.eval (R*x)=(H/R^2)*k.eval x := radialWeight_dilation rp profile
  have dw (x : ℝ) := derivative_dilation w x
  have scaled (x : ℝ) (hx : x≤A) : m (R*x)=H*n x := by
    dsimp [m,n]
    rw [suffix_dilation rp hp hx profile, mul_min_of_nonneg _ _ hp.le]
  let f := fun x => m x*g.derivative.eval x
  let v := fun x => n x*k.derivative.eval x
  have fc (x : ℝ) (hx : x≤A) : R*f (R*x)=(H^2/R^2)*v x := by
    dsimp only [f,v]
    rw [scaled x hx]
    linear_combination H*n x*dw x
  have changeVar := intervalIntegral.smul_integral_comp_mul_left (a:=(0:ℝ)) (b:=A) f R
  simp only [mul_zero,smul_eq_mul] at changeVar
  have sub : (∫ x in (0:ℝ)..A, R*f (R*x))=∫ x in (0:ℝ)..A, (H^2/R^2)*v x := by
    apply intervalIntegral.integral_congr; rw [uIcc_of_le ap]
    exact fun x hx => fc x hx.2
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,changeVar] at sub
  have z := scaled 0 ap
  have wz := w 0
  rw [mul_zero] at z wz
  change m (R*A)*g.eval (R*A)-m 0*g.eval 0-(∫ x in (0:ℝ)..R*A,f x)=
    (H^2/R^2)*(n A*k.eval A-n 0*k.eval 0-(∫ x in (0:ℝ)..A,v x))
  rw [scaled _ le_rfl,w,z,wz,sub]; ring

theorem FirstCrossing.scale {Q P : ℝ[X]} {R H Y a : ℝ} (rp : 0<R) (hp : 0<H)
    (profile : ∀ x, Q.eval (R*x)=H*P.eval x) (A : FirstCrossing P 1 Y a) :
    FirstCrossing Q 1 (H*Y) (R*a) := by
  have hit : P.eval a=Y := by simpa using A.hit
  have slope : 0<P.derivative.eval a := by simpa using A.slope
  have d := derivative_dilation profile a
  refine ⟨mul_pos rp A.radius,by simp [profile,hit],?_,?_⟩
  · intro x hx
    have vx : x/R∈Ico 0 a := ⟨div_nonneg hx.1 rp.le,(div_lt_iff₀ rp).mpr (by linarith only [hx.2])⟩
    have low := A.before (x/R) vx
    rw [one_mul] at low ⊢
    have eq := profile (x/R)
    rw [show R*(x/R)=x by field_simp] at eq
    exact eq.trans_lt (mul_lt_mul_of_pos_left low hp)
  · simp only [one_mul]
    exact pos_of_mul_pos_right (d.trans_gt (mul_pos hp slope)) rp.le

/-- Intrinsic positive costs at height HY in the physical polynomial
are H²/R² times those at Y in the normalized polynomial. -/
theorem positive_costs_dilation {Q P : ℝ[X]} {R H Y a : ℝ} (rp : 0<R) (hp : 0<H)
    (profile : ∀ x, Q.eval (R*x)=H*P.eval x) (zero : P.eval 0=0) (grow : Tendsto P.eval atTop atTop)
    (yp : 0<Y) (first : FirstCrossing P 1 Y a) :
    upperCostAt Q Q.derivative.divX (H*Y)=(H^2/R^2)*upperCostAt P P.derivative.divX Y ∧
    incomingCost Q Q.derivative.divX (H*Y)=(H^2/R^2)*incomingCost P P.derivative.divX Y := by
  have A := first.scale rp hp profile
  obtain ⟨vp,hit,after⟩ := largest_entry_spec zero grow yp
  let v := largestEntry P Y
  have last : IsGreatest {x : ℝ | 0<x ∧ Q.eval x=H*Y} (R*v) := by
    refine ⟨⟨mul_pos rp vp,(profile v).trans (congrArg (H*·) hit)⟩,?_⟩
    intro x hx
    by_contra! past
    have vx : v<x/R := (lt_div_iff₀ rp).mpr (by linarith only [past])
    have high := mul_lt_mul_of_pos_left (after (x/R) vx) hp
    rw [← profile,show R*(x/R)=x by field_simp,hx.2] at high
    exact high.false
  have largest : largestEntry Q (H*Y)=R*v := last.csSup_eq
  obtain ⟨u,au,atU,floor⟩ := postTurnHeight_attained P.continuous grow a
  have physical : IsLeast (Q.eval '' Ici (R*a)) (H*P.eval u) := by
    refine ⟨⟨R*u,mul_le_mul_of_nonneg_left au rp.le,profile u⟩,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    have ax : a≤x/R := (le_div_iff₀ rp).mpr (by change R*a≤x at hx; linarith only [hx])
    have eq := profile (x/R)
    rw [show R*(x/R)=x by field_simp] at eq
    exact (mul_le_mul_of_nonneg_left (floor (x/R) ax) hp.le).trans_eq eq.symm
  have minQ : postTurnHeight Q.eval (R*a)=H*postTurnHeight P.eval a := by rw [← atU]; exact physical.csInf_eq
  constructor
  · simp only [upperCostAt,first.firstEntry_eq,A.firstEntry_eq,upperCost,minQ]
    exact capped_cost_dilation rp hp profile first.radius.le _
  · rw [incomingCost,largest,incomingCost]
    exact capped_cost_dilation rp hp profile vp.le Y

end ClassicalLienard

