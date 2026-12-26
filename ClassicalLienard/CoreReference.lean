module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.CoreGerm
import all ClassicalLienard.Secant

public section

noncomputable section
namespace ClassicalLienard
open Polynomial Set Filter SparseLienard
open scoped Topology
open private potential_deriv from ClassicalLienard.Secant

private theorem terminal_face {P : ℝ[X]} {η A B c ρ s T h b₁ b₂ : ℝ} (G : CoreGerm P η)
    (ep : 0<η) (ap : 0<A) (ρp : 0<ρ) (ρ1 : ρ≤1) (side : s=1 ∨ s= -1)
    (large : 3<T) (room : T<h) (bp : b₁<0) (bm : b₂<0)
    (U : PotentialGraph (fun r => (quadraticCore P η (T^2) (faceTilt s)).eval (s*r)) 1 h b₁)
    (V : PotentialGraph (fun r => (quadraticCore P η (T^2) (faceTilt s)).eval ((-s)*r)) 1 h b₂)
    (uBound : ∀ y∈Icc b₁ h, A*(ordinateRadius U y)^2≤y+B)
    (vBound : ∀ y∈Icc b₂ h, A*(ordinateRadius V y)^2≤y+B)
    (small : ∀ r∈Icc 0 ρ, (quadraticCore P η (T^2) (faceTilt s)).eval (s*r)≤1/2)
    (odd : ∀ r≥0, A*r^2≤T+B → 0≤G.force s (T^2) r ∧ (ρ≤r → c/T^2≤G.force s (T^2) r))
    (even : ∀ x≥0, ∀ y≥0, A*x^2≤T+B → A*y^2≤T+B → x≤y →
      (y^2/2-x^2/2≤G.evenValue (T^2) y-G.evenValue (T^2) x ∧ G.evenValue (T^2) y-G.evenValue (T^2) x≤3*(y^2/2-x^2/2)))
    (dominates : (T+B)/(2*A)<c/T^2*Real.exp (T-2)) : b₂<b₁ := by
  by_contra! bad
  let r := ordinateRadius U
  let z := ordinateRadius V
  let d := fun y => ordinatePotential U y-ordinatePotential V y
  let v := fun y => G.evenValue (T^2) (r y)-G.evenValue (T^2) (z y)+G.force s (T^2) (r y)+G.force s (T^2) (z y)
  have uSpan : Icc b₂ T⊆Icc b₁ h := Icc_subset_Icc bad room.le
  have vSpan : Icc b₂ T⊆Icc b₂ h := Icc_subset_Icc_right room.le
  have dc : ContinuousOn d (Icc b₂ T) := (((ordinate_continuous U).mono uSpan).pow 2 |>.div_const 2).sub
    (((ordinate_continuous V).mono vSpan).pow 2 |>.div_const 2)
  have de (y : ℝ) (hy : y∈Ioo b₂ T) : HasDerivAt d (v y) y := by
    have hx := ordinate_nonneg U (uSpan (Ioo_subset_Icc_self hy))
    have hz := ordinate_nonneg V (vSpan (Ioo_subset_Icc_self hy))
    have up := (G.faces_eval ep side (sq_pos_of_pos (by linarith : 0<T)) hx).1
    have um := (G.faces_eval ep side (sq_pos_of_pos (by linarith : 0<T)) hz).2
    convert! (potential_deriv U ⟨bad.trans_lt hy.1,hy.2.trans room⟩).sub
      (potential_deriv V ⟨hy.1,hy.2.trans room⟩) using 1
    dsimp only [v,r,z]; rw [up,um]; ring
  have inputs {y : ℝ} (hy : y∈Icc b₂ T) : 0≤r y ∧ 0≤z y ∧ A*(r y)^2≤T+B ∧ A*(z y)^2≤T+B :=
    ⟨ordinate_nonneg U (uSpan hy),ordinate_nonneg V (vSpan hy),(uBound _ (uSpan hy)).trans (by linarith only [hy.2]),
      (vBound _ (vSpan hy)).trans (by linarith only [hy.2])⟩
  have start : 0≤d b₂ := by
    simp only [d,ordinatePotential,ordinateRadius,V.finish,zero_pow (by decide : 2≠0),zero_div,sub_zero]
    positivity
  have strip := potential_lower_strip U (lt_trans large room) (by linarith) (δ:=ρ^2/2)
    (half_pos (sq_pos_of_pos ρp)) (by nlinarith only [pow_le_one₀ ρp.le ρ1 (n:=2)])
    (fun x xp near => small x ⟨xp,(sq_le_sq₀ xp ρp.le).mp (by linarith only [near])⟩)
  have growth := forced_growth (l:=b₂) (Y:=T) (c:=c/T^2) (by linarith) (by linarith) dc de start (by
    intro y hy neg
    obtain ⟨rn,zn,rb,zb⟩ := inputs (Ioo_subset_Icc_self hy)
    change (r y)^2/2-(z y)^2/2<0 at neg
    have ord : r y≤z y := (sq_le_sq₀ rn zn).mp (by linarith only [neg])
    have slope := (even _ rn _ zn rb zb ord).2
    change 3*((r y)^2/2-(z y)^2/2)≤_
    dsimp only [v]; linarith only [slope,(odd _ rn rb).1,(odd _ zn zb).1]) (by
    intro y hy yes
    obtain ⟨rn,zn,rb,zb⟩ := inputs (Ioo_subset_Icc_self hy)
    change 0≤(r y)^2/2-(z y)^2/2 at yes
    have ord : z y≤r y := (sq_le_sq₀ zn rn).mp (by linarith only [yes])
    have slope := (even _ zn _ rn zb rb ord).1
    change (r y)^2/2-(z y)^2/2≤_
    dsimp only [v]; linarith only [slope,(odd _ rn rb).1,(odd _ zn zb).1]) (by
    intro y hy yes
    have hy' : y∈Icc b₂ T := ⟨by linarith only [hy.1,bm],by linarith only [hy.2,large]⟩
    obtain ⟨rn,zn,rb,zb⟩ := inputs hy'
    have rs := strip y (Ioo_subset_Icc_self hy)
    change ρ^2/2≤(r y)^2/2 at rs
    change 0≤(r y)^2/2-(z y)^2/2 at yes
    have ord : z y≤r y := (sq_le_sq₀ zn rn).mp (by linarith only [yes])
    have more : ρ≤r y := (sq_le_sq₀ ρp.le rn).mp (by linarith only [rs])
    have slope := (even _ zn _ rn zb rb ord).1
    dsimp only [v]; linarith only [slope,yes,(odd _ rn rb).2 more,(odd _ zn zb).1])
  have hT := uBound T ⟨bad.trans (by linarith),room.le⟩
  have cap : d T≤(T+B)/(2*A) := by
    apply (le_div_iff₀ (by positivity)).mpr
    change ((r T)^2/2-(z T)^2/2)*(2*A)≤_
    nlinarith only [hT,mul_nonneg ap.le (sq_nonneg (z T))]
  exact dominates.not_ge (growth.trans cap)

/-- The two signs of the common reference at the physical parameter faces,
uniform in the sense of a single lower scale bound. -/
theorem core_reference_faces {P : ℝ[X]} {η Y : ℝ} (G : CoreGerm P η) (ep : 0<η) (yp : 0<Y)
    (zero : P.eval 0=0) (slope : P.derivative.eval 0=0) (deg : 2<P.natDegree)
    (par : Even P.natDegree) (top : 0<P.leadingCoeff) (positive : ∀ x : ℝ, x≠0 → 0<P.eval x) :
    ∀ᶠ L : ℝ in atTop, 0<displacement (quadraticCore P η L (-1)) (verticalScale η L*Y) ∧
      displacement (quadraticCore P η L 0) (verticalScale η L*Y)<0 := by
  have germ : P.coeff 2=η := by
    have identity : P=G.evenPart.comp (X^2)+X^3*G.oddFactor := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply Set.Infinite.mono (s:={x : ℝ | 0≤x}) _ (Ici_infinite (0:ℝ))
      intro x hx; simpa using G.sides 1 (.inl rfl) x hx
    have one : G.evenPart.coeff 1=η := by
      have sl := G.slope
      rw [← coeff_zero_eq_eval_zero,coeff_derivative] at sl
      simpa using sl
    rw [identity,coeff_add,← expand_eq_comp_X_pow,coeff_expand (by decide : 0<2),coeff_X_pow_mul']
    norm_num [one]
  obtain ⟨c₀,cp,floor⟩ := quadratic_minorant zero slope (germ ▸ ep) positive deg.le par top
  obtain ⟨A,ap,B,_,barrier⟩ := core_parabolic_bound ep cp floor
  obtain ⟨ρ,ρp,ρ1,small⟩ := G.small_radius ep
  obtain ⟨c,cp',bounds⟩ := G.face_bounds ep ap B ρp
  have tlarge : ∀ᶠ T : ℝ in atTop, T<verticalScale η (T^2)*Y := by
    filter_upwards [(tendsto_pow_atTop (α:=ℝ) (by decide : 3≠0)).eventually_gt_atTop (η/Y),eventually_gt_atTop (0:ℝ)] with T gt tp
    have high := (div_lt_iff₀ yp).mp gt
    dsimp only [verticalScale]
    field_simp
    exact high
  have faster := (Real.tendsto_exp_div_pow_atTop 3).eventually_gt_atTop (Real.exp 2/(A*c))
  have dom : ∀ᶠ T : ℝ in atTop, (T+B)/(2*A)<c/T^2*Real.exp (T-2) := by
    filter_upwards [faster,eventually_gt_atTop (max 0 B)] with T fast big
    have tp := (le_max_left ..).trans_lt big
    have smallB := (le_max_right ..).trans_lt big
    rw [Real.exp_sub]
    field_simp at fast ⊢
    nlinarith only [fast,mul_lt_mul_of_pos_right smallB (mul_pos (sq_pos_of_pos tp) (Real.exp_pos 2))]
  have squares : ∀ᶠ T : ℝ in atTop, ∀ s, s=1 ∨ s= -1 →
      lowerHit (field (quadraticCore P η (T^2) (faceTilt s)) 1) (-s) (verticalScale η (T^2)*Y) <
      lowerHit (field (quadraticCore P η (T^2) (faceTilt s)) 1) s (verticalScale η (T^2)*Y) := by
    filter_upwards [tlarge,bounds,dom,eventually_gt_atTop (3:ℝ)] with T room all dominates large s side
    have t1 : 1≤T := by linarith
    have sq1 : 1≤T^2 := one_le_pow₀ t1
    have lp := zero_lt_one.trans_le sq1
    have rot : faceTilt s∈Icc (-1:ℝ) 0 := by rcases side with rfl|rfl <;> norm_num [faceTilt]
    have unit : s*s=1 := by rcases side with rfl|rfl <;> norm_num
    have opp : -s=1 ∨ -s= -1 := by rcases side with rfl|rfl <;> norm_num
    have flies := core_bilateral zero slope deg par top ep lp rot ((by linarith : 0<T).trans room)
    obtain ⟨b₁,⟨F⟩⟩ := flies s (by simpa using side)
    obtain ⟨b₂,⟨H⟩⟩ := flies (-s) (by simpa using opp)
    obtain ⟨U,ub⟩ := physical_radius_bound unit F (barrier _ lp _ rot unit F)
    have unit' : (-s)*(-s)=1 := by simpa using unit
    obtain ⟨V,vb⟩ := physical_radius_bound unit' H (barrier _ lp _ rot unit' H)
    rw [lowerHit_eq F,lowerHit_eq H]
    exact terminal_face G ep ap ρp ρ1 side large room F.lower_neg H.lower_neg U V ub vb
      (small _ sq1 s side _ rot) (all s side).1 (all s side).2 dominates
  filter_upwards [Real.tendsto_sqrt_atTop.eventually squares,eventually_gt_atTop (0:ℝ)] with L h lp
  have right := h 1 (.inl rfl)
  have left := h (-1) (.inr rfl)
  rw [Real.sq_sqrt lp.le] at right left
  norm_num [faceTilt] at right left
  exact ⟨sub_pos.mpr left,sub_neg.mpr right⟩

theorem core_matched_reference {P : ℝ[X]} {η Y : ℝ} (G : CoreGerm P η) (ep : 0<η) (yp : 0<Y)
    (zero : P.eval 0=0) (slope : P.derivative.eval 0=0) (deg : 2<P.natDegree)
    (par : Even P.natDegree) (top : 0<P.leadingCoeff) (positive : ∀ x : ℝ, x≠0 → 0<P.eval x) :
    ∀ᶠ L : ℝ in atTop, ∃! a, a∈Ioo (-1:ℝ) 0 ∧ displacement (quadraticCore P η L a) (verticalScale η L*Y)=0 := by
  filter_upwards [core_reference_faces G ep yp zero slope deg par top positive,eventually_gt_atTop (0:ℝ)] with L faces lp
  apply reference_of_face_signs (P:=rescaled P L (verticalScale η L))
  · simp [zero]
  · intro a rot
    exact core_bilateral zero slope deg par top ep lp rot (mul_pos (div_pos (sq_pos_of_pos lp) ep) yp)
  · exact faces.1
  · exact faces.2

end ClassicalLienard

