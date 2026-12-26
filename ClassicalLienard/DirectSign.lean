module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.DirectMarks

public section

noncomputable section
namespace ClassicalLienard.Cap
open Set Filter Polynomial SparseLienard
open scoped Topology
attribute [local irreducible] field lowerHit levelLaunch chart radialChart
set_option maxHeartbeats 900000

private theorem direct_order {B V e ε a H p n : ℝ} (speed : 0<ε) (step : 0<a)
    (pos : p<H) (neg : n<H) (margin : B*V≤ -e)
    (close : |(-ε/a)*Real.log ((H-p)/(H-n))-V|<e/(|B|+1)) : 0<B*(n-p) := by
  let l := Real.log ((H-p)/(H-n))
  have be := (abs_nonneg B).trans_lt (lt_add_one |B|)
  have small := (lt_div_iff₀ be).mp close
  have ae := abs_nonneg ((-ε/a)*l-V)
  have bound : B*((-ε/a)*l-V)<e := by
    apply lt_of_le_of_lt (le_abs_self _)
    rw [abs_mul]
    linarith only [small,ae]
  have prod : (-ε/a)*(B*l)<0 := by linarith only [bound,margin]
  have good : 0<B*l := pos_of_mul_neg_right prod (div_neg_of_neg_of_pos (neg_neg_of_pos speed) step).le
  have rat := div_pos (sub_pos.mpr pos) (sub_pos.mpr neg)
  rcases mul_pos_iff.mp good with ⟨bp,plus⟩|⟨bn,minus⟩
  · have large := (one_lt_div (sub_pos.mpr neg)).mp ((Real.log_pos_iff rat.le).mp plus)
    exact mul_pos bp (by linarith only [large])
  · have small := (div_lt_one (sub_pos.mpr neg)).mp ((Real.log_neg_iff rat).mp minus)
    exact mul_pos_of_neg_of_neg bn (by linarith only [small])

private theorem physical_direct {P : ℝ[X]} {m j : ℕ} (degree : P.natDegree=m) (jm : j < m)
    {σ R b x : ℝ} {w : ℝ×ℝ} (rp : 0<R)
    (S : DescendingMark (chart P m j b R⁻¹ w) ((R/R^m)^2) σ 1 x) (lower : S.lower= -(1/2)) :
    Nonempty (HalfFlight (field (exterior P m j P.leadingCoeff b R w.1 w.2) 1) σ (R^m*S.upper) (-(R^m/2))) := by
  let F := chart P m j b R⁻¹ w
  have p := pow_pos rp m
  have scaled := S.flight.rescale rp p
  have literal : rescaled F R (R^m)=exterior P m j P.leadingCoeff b R w.1 w.2 := by
    apply Polynomial.funext; intro x
    rw [eval_rescaled,chart_scale degree jm rp,show R*(x/R)=x by field_simp]
  change HalfFlight (field (rescaled F R (R^m)) ((R/R^m)^2*(R^m/R)^2)) σ _ _ at scaled
  rw [literal,show (R/R^m)^2*(R^m/R)^2=1 by field_simp,lower,show R^m*(-(1/2))= -(R^m/2) by ring] at scaled
  exact ⟨scaled⟩

private theorem displacement_at_right {P : ℝ[X]} {s h k y : ℝ}
    (A : HalfFlight (field P 1) 1 h y) (B : HalfFlight (field P 1) (-1) k y)
    (existsLeft : ∃ b, Nonempty (HalfFlight (field P 1) (-1) h b)) (sign : 0<s*(k-h)) :
    0<s*displacement P h := by
  obtain ⟨z,⟨F⟩⟩ := existsLeft
  rw [displacement,lowerHit_eq A,lowerHit_eq F]
  rcases mul_pos_iff.mp sign with ⟨plus,pos⟩|⟨minus,neg⟩
  · exact mul_pos plus (sub_pos.mpr (strict_hit_of_launch zero_lt_one (by norm_num) F B (sub_pos.mp pos)))
  · exact mul_pos_of_neg_of_neg minus (sub_neg.mpr (strict_hit_of_launch zero_lt_one (by norm_num) B F (sub_neg.mp neg)))

/-- At the true direct launch from the right the displacement has
sign b(2-g). Every prescribed bounded right-hand entrance precedes it. -/
theorem direct_sample {P : ℝ[X]} {m j : ℕ} (degree : P.natDegree=m) (gm : 2 < m) (jm : j < m) (jp : 1 < j)
    (even : Even m) (jo : Odd j) (cp : 0<P.leadingCoeff) (nz : P.coeff j≠0) (high : ∀ i, j < i → Odd i → P.coeff i=0)
    (zero : P.eval 0=0) (focus : |P.derivative.eval 0|<2) (M B y : ℝ) (D : DescendingCuts (crest m P.leadingCoeff) 1)
    {u e : ℝ} (up : 1<u) (target : crest m P.leadingCoeff u= -(1/2)) (ep : 0<e) {w : ℝ → ℝ×ℝ}
    (boxed : ∀ᶠ R in atTop, w R∈Icc (-M) M ×ˢ Icc (-M) M)
    (margin : ∀ᶠ R in atTop, B*jetVariation P m j u (w R)≤ -e)
    (refs : ∀ᶠ R in atTop, referenceHeight P m j (P.coeff j) R 1 1 (w R)=referenceHeight P m j (P.coeff j) R 1 (-1) (w R)) :
    ∀ᶠ R in atTop, let b := P.coeff j
      let W := exterior P m j P.leadingCoeff b R (w R).1 (w R).2
      let H := R^m*referenceHeight P m j b R 1 1 (w R)
      ∃ h∈Ioo 0 H, R^m*levelLaunch P m j b 1 R D.left D.right (w R) y<h ∧ 0<B*displacement W h := by
  let b := P.coeff j
  let err := fun R : ℝ => D.cut/(2*R^(j-1))
  have flat : Tendsto err atTop (𝓝 0) := tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by omega : j-1≠0)).const_mul_atTop (by norm_num : (0:ℝ)<2))
  have comp := cap_log_difference degree gm jm jp even jo cp nz high zero focus M zero_lt_one D up target flat (div_pos ep (by positivity : 0 < |B|+1))
  have shots {σ : ℝ} (s : σ=1 ∨ σ= -1) := direct_marks degree gm jm jp even cp zero focus b M σ s D
  have strip := full_reference_strip degree gm jm even cp zero focus b M (-1) (.inr rfl) zero_lt_one D
  have sample := selected_physical_mark degree gm jm even cp zero focus b M |y| 1 (.inl rfl) zero_lt_one D
  have limit := canonical_hit_limit degree gm jm even cp zero focus b M 1 (.inl rfl) zero_lt_one D tendsto_id boxed (tendsto_const_nhds (x:=y))
  let low := incomingHit P 1 1 y-1
  have ltLow : low < incomingHit P 1 1 y := sub_one_lt _
  have far := (tendsto_pow_atTop (by omega : m≠0) (α:=ℝ)).eventually_gt_atTop (-(2*low))
  filter_upwards [boxed,margin,refs,comp,shots (.inl rfl),shots (.inr rfl),strip,sample,limit.eventually_const_lt ltLow,far,
    eventually_gt_atTop (0:ℝ)] with R hw hm eq compare right left stripL sectionData lower large rp
  intro b W H
  have powp := pow_pos rp m
  obtain ⟨x,hx,S,sl,sr,sc,sa,sb,sg⟩ := right (w R) hw
  obtain ⟨z,hz,T,tl,tr,tc,ta,tb,tg⟩ := left (w R) hw
  have same := sr.trans (eq.trans tr.symm)
  have est := compare (w R) hw x hx z hz S T sc tc sa sb ta tb sg tg
  rw [← same] at est
  have tk := T.upper_lt.trans_eq same.symm
  have ori := direct_order (sq_pos_of_pos (div_pos rp powp)) (div_pos (by norm_num) (pow_pos rp _)) S.upper_lt tk hm est
  let h := R^m*S.upper
  have hp := mul_pos powp S.flight.upper_pos
  have endH : h<H := mul_lt_mul_of_pos_left (S.upper_lt.trans_eq sr) powp
  have A := (physical_direct degree jm rp S sl).some
  have C := (physical_direct degree jm rp T tl).some
  have Bsign : 0<B*(R^m*T.upper-h) := by
    change 0<B*(R^m*T.upper-R^m*S.upper); rw [← mul_sub,mul_left_comm]; exact mul_pos powp ori
  have leftDom := (stripL (w R) hw).2
  rw [← eq] at leftDom
  refine ⟨h,⟨hp,endH⟩,?_,displacement_at_right A C (leftDom h ⟨hp,by simpa only [mul_one] using endH.le⟩) Bsign⟩
  obtain ⟨_,_,U,_,eu,_⟩ := sectionData (w R) hw y le_rfl
  have small : -(R^m/2)<U.lower := by
    dsimp only [id_eq] at lower
    rw [← eu,lowerHit_eq U.flight] at lower
    linarith only [large,lower]
  rw [← eu]
  rcases lt_trichotomy U.upper h with lt|eq'|gt
  · exact lt
  · have sameHit := (eq' ▸ U.flight).unique_hit A
    exact (small.ne sameHit.2.symm).elim
  · exact (small.asymm (strict_hit_of_launch zero_lt_one (by norm_num) A U.flight gt)).elim

end ClassicalLienard.Cap

