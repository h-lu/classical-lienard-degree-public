module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.ReferenceStrip
public import SparseLienard.ScaledRadialAction

@[expose] public section

noncomputable section
namespace ClassicalLienard
open Polynomial Set Filter SparseLienard
open scoped Topology

/-- The quadratic even and positive cubic odd germs, with the even part
expressed as a polynomial in the squared radius. -/
structure CoreGerm (P : ℝ[X]) (η : ℝ) where
  evenPart : ℝ[X]
  oddFactor : ℝ[X]
  axis : evenPart.eval 0=0
  slope : evenPart.derivative.eval 0=η
  cubic : 0<oddFactor.eval 0
  sides : ∀ s, s=1 ∨ s= -1 → ∀ r≥0, P.eval (s*r)=evenPart.eval (r^2)+s*r^3*oddFactor.eval r

def faceTilt (s : ℝ) := (s-1)/2

def CoreGerm.evenValue {P : ℝ[X]} {η : ℝ} (G : CoreGerm P η) (L r : ℝ) :=
  L^2/η*G.evenPart.eval ((r/L)^2)

def CoreGerm.force {P : ℝ[X]} {η : ℝ} (G : CoreGerm P η) (s L r : ℝ) :=
  s*(r^3/(L*η)*G.oddFactor.eval (r/L)+faceTilt s*r)

theorem CoreGerm.faces_eval {P : ℝ[X]} {η s L r : ℝ} (G : CoreGerm P η) (ep : 0<η)
    (side : s=1 ∨ s= -1) (lp : 0<L) (rp : 0≤r) :
    (quadraticCore P η L (faceTilt s)).eval (s*r)=G.evenValue L r+G.force s L r ∧
    (quadraticCore P η L (faceTilt s)).eval ((-s)*r)=G.evenValue L r-G.force s L r := by
  have opp : -s=1 ∨ -s= -1 := by rcases side with rfl|rfl <;> norm_num
  have small := div_nonneg rp lp.le
  simp only [core_eval,verticalScale,CoreGerm.evenValue,CoreGerm.force,mul_div_assoc,
    G.sides s side _ small,G.sides (-s) opp _ small]
  constructor <;> field_simp <;> ring

theorem CoreGerm.small_radius {P : ℝ[X]} {η : ℝ} (G : CoreGerm P η) (ep : 0<η) :
    ∃ ρ>0, ρ≤1 ∧ ∀ L≥1, ∀ s, s=1 ∨ s= -1 → ∀ a∈Icc (-1:ℝ) 0, ∀ r∈Icc 0 ρ,
      (quadraticCore P η L a).eval (s*r)≤1/2 := by
  obtain ⟨D,db⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn G.evenPart.divX.continuous.continuousOn
  obtain ⟨B,bb⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn G.oddFactor.continuous.continuousOn
  let K := (|D|+|B|)/η+1
  have kp : 0<K := by dsimp [K]; positivity
  let ρ := min 1 (1/(2*K))
  refine ⟨ρ,lt_min zero_lt_one (by positivity),min_le_left ..,?_⟩
  intro L lp s side a rot r hr
  have pos := zero_lt_one.trans_le lp
  have rn := hr.1
  have one : r≤1 := hr.2.trans (min_le_left ..)
  have rr : r/L≤1 := (div_le_one pos).mpr (one.trans lp)
  have nn := div_nonneg rn pos.le
  have small : (r/L)^2∈Icc 0 1 := ⟨sq_nonneg _,pow_le_one₀ nn rr⟩
  have de : |G.evenPart.divX.eval ((r/L)^2)|≤|D| := (db _ small).trans (le_abs_self _)
  have be : |G.oddFactor.eval (r/L)|≤|B| := (bb _ ⟨nn,rr⟩).trans (le_abs_self _)
  have ev := divX_eval_sub_axis G.evenPart ((r/L)^2)
  rw [G.axis,sub_zero] at ev
  have eq : (quadraticCore P η L a).eval (s*r)= r^2/η*G.evenPart.divX.eval ((r/L)^2)+
      s*(r^3/(L*η))*G.oddFactor.eval (r/L)+a*s*r := by
    rw [core_eval,verticalScale,mul_div_assoc,G.sides s side _ nn,← ev]; field_simp
  have sn : |s|=1 := by rcases side with rfl|rfl <;> norm_num
  have an : |a|≤1 := abs_le.mpr ⟨rot.1,rot.2.trans zero_le_one⟩
  have sq : r^2≤r := by simpa [pow_two] using mul_le_mul_of_nonneg_left one rn
  have cb : r^3≤r := calc
    r^3 = r^2*r := pow_succ ..
    _ ≤ r*r := mul_le_mul_of_nonneg_right sq rn
    _ ≤ r := by simpa only [pow_two] using sq
  have scale : r^3/(L*η)≤r/η := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right ((div_le_self (pow_nonneg rn 3) lp).trans cb) ep.le
  have even := mul_le_mul (div_le_div_of_nonneg_right sq ep.le) de (abs_nonneg _) (div_nonneg rn ep.le)
  have odd := mul_le_mul scale be (abs_nonneg _) (div_nonneg rn ep.le)
  have ax : a*s≤1 := (le_abs_self _).trans (by simpa [abs_mul,sn] using an)
  have rc : K*r≤1/2 := by
    have bound := (le_div_iff₀ (show 0<2*K by positivity)).mp (hr.2.trans (min_le_right ..))
    linarith only [bound]
  rw [eq]
  have cost : r/η*|D|+r/η*|B|+r=K*r := by dsimp only [K]; ring
  apply le_trans _ (cost.trans_le rc)
  apply add_le_add _ (by simpa using mul_le_mul_of_nonneg_right ax rn)
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_left (le_abs_self _) (div_nonneg (sq_nonneg r) ep.le)).trans even
  · apply (le_abs_self _).trans
    simpa only [abs_mul,sn,one_mul,abs_of_nonneg (div_nonneg (pow_nonneg rn 3) (mul_nonneg pos.le ep.le))] using odd

private theorem near_axis {P : ℝ[X]} {η : ℝ} (G : CoreGerm P η) (ep : 0<η) :
    ∃ u>0, u≤1 ∧ ∀ z∈Icc 0 u, η/2≤G.evenPart.derivative.eval z ∧
      G.evenPart.derivative.eval z≤3*η/2 ∧ G.oddFactor.eval 0/2≤G.oddFactor.eval z ∧
      G.oddFactor.eval z≤2*G.oddFactor.eval 0 := by
  have de := G.evenPart.derivative.continuous.tendsto 0
  have od := G.oddFactor.continuous.tendsto 0
  rw [G.slope] at de
  have near := ((de.eventually_const_lt (half_lt_self ep)).and (de.eventually_lt_const (by linarith : η<3*η/2))).and
    ((od.eventually_const_lt (half_lt_self G.cubic)).and (od.eventually_lt_const (by linarith only [G.cubic] : G.oddFactor.eval 0<2*G.oddFactor.eval 0)))
  obtain ⟨e,ep',band⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨min 1 (e/2),lt_min zero_lt_one (half_pos ep'),min_le_left ..,?_⟩
  intro z hz
  have inside : z∈Metric.ball 0 e := by
    rw [Metric.mem_ball,Real.dist_0_eq_abs,abs_of_nonneg hz.1]
    exact (hz.2.trans (min_le_right ..)).trans_lt (half_lt_self ep')
  obtain ⟨⟨a,b⟩,c,d⟩ := band inside
  exact ⟨a.le,b.le,c.le,d.le⟩

/-- Uniform profile estimates on the actual range A r² ≤ T+B of the
parabolic barrier, for the physical scale L=T² and section y=T. -/
theorem CoreGerm.face_bounds {P : ℝ[X]} {η A ρ : ℝ} (G : CoreGerm P η) (ep : 0<η)
    (ap : 0<A) (B : ℝ) (ρp : 0<ρ) :
    ∃ c>0, ∀ᶠ T : ℝ in atTop, ∀ s, s=1 ∨ s= -1 →
      (∀ r≥0, A*r^2≤T+B → 0≤G.force s (T^2) r ∧ (ρ≤r → c/T^2≤G.force s (T^2) r)) ∧
      ∀ x≥0, ∀ y≥0, A*x^2≤T+B → A*y^2≤T+B → x≤y →
        (y^2/2-x^2/2≤G.evenValue (T^2) y-G.evenValue (T^2) x ∧
         G.evenValue (T^2) y-G.evenValue (T^2) x≤3*(y^2/2-x^2/2)) := by
  obtain ⟨u,up,u1,coef⟩ := near_axis G ep
  let b := G.oddFactor.eval 0
  have bp : 0<b := G.cubic
  let c := min (ρ^3*(b/2)/η) (ρ/2)
  refine ⟨c,lt_min (by positivity) (half_pos ρp),?_⟩
  have narrow : Tendsto (fun T : ℝ => (T+B)/T^2) atTop (𝓝 0) := by
    have lim := tendsto_inv_atTop_zero.add ((tendsto_const_nhds (x:=B)).div_atTop (tendsto_pow_atTop (α:=ℝ) (by decide : 2≠0)))
    simp only [add_zero] at lim
    apply lim.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T tp
    field_simp
  have budget := lt_min ap (div_pos (mul_pos ap ep) (by positivity : 0<4*b))
  filter_upwards [eventually_gt_atTop (1:ℝ),tendsto_inv_atTop_zero.eventually_lt_const up,
    narrow.eventually_lt_const budget] with T large inv budget s side
  have tp := zero_lt_one.trans large
  have sqp := sq_pos_of_pos tp
  have sq1 : 1≤T^2 := one_le_pow₀ large.le
  have bounds {r : ℝ} (rn : 0≤r) (hr : A*r^2≤T+B) : r/T^2∈Icc 0 u ∧
      r^2/T^2*(2*b)≤η/2 := by
    have Ainc := (div_lt_iff₀ sqp).mp (budget.trans_le (min_le_left ..))
    have rT : r≤T := by
      by_contra! gt
      nlinarith only [Ainc,hr,mul_pos ap (sub_pos.mpr (pow_lt_pow_left₀ gt tp.le (by decide : 2≠0)))]
    have zsmall : r/T^2≤T⁻¹ := by apply (div_le_iff₀ sqp).mpr; simpa [pow_two,tp.ne'] using rT
    have cost := (lt_div_iff₀ (by positivity : 0<4*b)).mp (budget.trans_le (min_le_right ..))
    refine ⟨⟨div_nonneg rn sqp.le,zsmall.trans inv.le⟩,?_⟩
    field_simp at cost ⊢
    apply le_of_mul_le_mul_left (a:=A) _ ap
    nlinarith only [cost,mul_le_mul_of_nonneg_right hr (by positivity : 0≤4*b)]
  constructor
  · intro r rn hr
    obtain ⟨loc,low⟩ := bounds rn hr
    obtain ⟨_,_,co,cu⟩ := coef _ loc
    change b/2≤_ at co
    change _≤2*b at cu
    rcases side with rfl|rfl
    · have base := mul_le_mul_of_nonneg_left co (div_nonneg (pow_nonneg rn 3) (mul_pos sqp ep).le)
      have eq : G.force 1 (T^2) r=r^3/(T^2*η)*G.oddFactor.eval (r/T^2) := by norm_num [CoreGerm.force,faceTilt]
      rw [eq]
      refine ⟨(mul_nonneg (by positivity) (half_pos bp).le).trans base,?_⟩
      intro above
      apply le_trans _ base
      have cmp : c≤r^3*(b/2)/η := (min_le_left ..).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ρp.le above 3) (half_pos bp).le) ep.le)
      convert! div_le_div_of_nonneg_right cmp sqp.le using 1
      ring
    · have bound := mul_le_mul_of_nonneg_left cu (div_nonneg (pow_nonneg rn 3) (mul_pos sqp ep).le)
      have small : r^3/(T^2*η)*(2*b)≤r/2 := by
        convert! mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right low ep.le) rn using 1 <;> field_simp
      have eq : G.force (-1) (T^2) r=r-r^3/(T^2*η)*G.oddFactor.eval (r/T^2) := by norm_num [CoreGerm.force,faceTilt]; ring
      rw [eq]
      have useful : r/2≤r-r^3/(T^2*η)*G.oddFactor.eval (r/T^2) := by linarith only [bound,small]
      exact ⟨(div_nonneg rn (by norm_num : (0:ℝ)≤2)).trans useful,fun h => (div_le_self (le_min (by positivity) (div_nonneg ρp.le (by norm_num : (0:ℝ)≤2))) sq1).trans
        ((min_le_right ..).trans ((div_le_div_of_nonneg_right h (by norm_num : (0:ℝ)≤2)).trans useful))⟩
  · intro x xp y yp xb yb xy
    obtain ⟨xloc,_⟩ := bounds xp xb
    obtain ⟨yloc,_⟩ := bounds yp yb
    let a := (x/T^2)^2
    let b' := (y/T^2)^2
    have inc : a≤b' := pow_le_pow_left₀ xloc.1 (div_le_div_of_nonneg_right xy sqp.le) 2
    rcases inc.eq_or_lt with eq|lt
    · have ex : y^2=x^2 := by dsimp only [a,b'] at eq; field_simp at eq; linarith
      simp only [CoreGerm.evenValue,show (y/T^2)^2=(x/T^2)^2 from eq.symm,ex,sub_self,mul_zero,le_refl,and_self]
    · obtain ⟨z,hz,sl⟩ := exists_deriv_eq_slope G.evenPart.eval lt G.evenPart.continuous.continuousOn G.evenPart.differentiable.differentiableOn
      have inBand : z∈Icc 0 u := ⟨(sq_nonneg _).trans hz.1.le,hz.2.le.trans (by
        change (y/T^2)^2≤u; rw [sq]; exact le_trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (yloc.2.trans u1) yloc.1) yloc.2)⟩
      obtain ⟨lower,upper,_,_⟩ := coef _ inBand
      rw [← (G.evenPart.hasDerivAt z).deriv,sl] at lower upper
      have dl := (le_div_iff₀ (sub_pos.mpr lt)).mp lower
      have du := (div_le_iff₀ (sub_pos.mpr lt)).mp upper
      have scale : 0≤(T^2)^2/η := by positivity
      dsimp only [CoreGerm.evenValue]
      constructor
      · convert! mul_le_mul_of_nonneg_left dl scale using 1 <;> dsimp [a,b'] <;> field_simp
      · convert! mul_le_mul_of_nonneg_left du scale using 1 <;> dsimp [a,b'] <;> field_simp

end ClassicalLienard

