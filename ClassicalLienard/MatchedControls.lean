module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.DoubleMatch
public import ClassicalLienard.MatchedSections

public section

noncomputable section
namespace ClassicalLienard.Cap
open Set Filter Polynomial SparseLienard
open scoped Topology
attribute [local irreducible] field lowerHit levelLaunch jetVariation
set_option maxHeartbeats 800000

/-- Shrink vertically while preserving uniform strict signs on the two
vertical faces. The center and width in the horizontal direction are fixed. -/
private theorem two_faces (J : ℝ×ℝ → ℝ) (cc : Continuous J) {a b ρ : ℝ}
    (left : J (a,0)<0) (right : 0<J (b,0)) (rp : 0<ρ) :
    ∃ d∈Ioo 0 ρ, ∃ e>0, (∀ θ∈Icc (-d) d, J (a,θ)≤ -e) ∧ (∀ θ∈Icc (-d) d, e≤J (b,θ)) := by
  let e := min (-J (a,0)) (J (b,0))/2
  have ep : 0<e := half_pos (lt_min (neg_pos.mpr left) right)
  have lo : J (a,0)< -e := by dsimp [e]; linarith only [min_le_left (-J (a,0)) (J (b,0)),left]
  have hi : e<J (b,0) := by dsimp [e]; linarith only [min_le_right (-J (a,0)) (J (b,0)),right]
  have cl : Continuous (fun θ : ℝ => J (a,θ)) := cc.comp (continuous_const.prodMk continuous_id)
  have cr : Continuous (fun θ : ℝ => J (b,θ)) := cc.comp (continuous_const.prodMk continuous_id)
  have nb := (cl.continuousAt.eventually_lt continuousAt_const lo).and (continuousAt_const.eventually_lt cr.continuousAt hi)
  obtain ⟨r,positive,all⟩ := Metric.eventually_nhds_iff.mp nb
  let d := min r ρ/2
  have dpos : 0<d := half_pos (lt_min positive rp)
  have dr := (half_lt_self (lt_min positive rp)).trans_le (min_le_left r ρ)
  have small := (half_lt_self (lt_min positive rp)).trans_le (min_le_right r ρ)
  have each (θ : ℝ) (ht : θ∈Icc (-d) d) := all (y:=θ) (by
    rw [Real.dist_eq,sub_zero]; exact (abs_le.mpr ht).trans_lt dr)
  exact ⟨d,⟨dpos,small⟩,e,ep,fun θ ht => (each θ ht).1.le,fun θ ht => (each θ ht).2.le⟩

/-- Unconditional two-control calibration of the actual classical cap
for both parity families. The horizontal control stays nonzero and the
direct level has a fixed strict margin, for the very same controls. -/
theorem matched_controls {P : ℝ[X]} {m j g : ℕ} (degree : P.natDegree=m) (gm : 6 ≤ m) (exps : m=j+g)
    (gap : g=1 ∨ g=3) (even : Even m) (jo : Odd j) (cp : 0<P.leadingCoeff) (nz : P.coeff j≠0)
    (high : ∀ i, j < i → Odd i → P.coeff i=0) (zero : P.eval 0=0) (focus : |P.derivative.eval 0|<2)
    (Δ : ℝ) {H : ℝ} (hp : 0<H) (D : DescendingCuts (crest m P.leadingCoeff) H) :
    ∃ v u lam₀ : ℝ, 1<v ∧ v<u ∧ crest m P.leadingCoeff v=0 ∧ crest m P.leadingCoeff u= -(1/2) ∧
      ∀ ρ>0, ∃ M>0, ∃ e>0, ∃ w : ℝ → ℝ×ℝ, ∀ᶠ R in atTop,
        w R∈Icc (-M) M ×ˢ Icc (-M) M ∧ |(w R).1-lam₀|<ρ ∧ |(w R).2|<ρ ∧ (w R).1≠0 ∧
        (P.coeff j*(2-(g:ℝ)))*jetVariation P m j u (w R)≤ -e ∧
        referenceHeight P m j (P.coeff j) R H 1 (w R)=referenceHeight P m j (P.coeff j) R H (-1) (w R) ∧
        levelLaunch P m j (P.coeff j) 1 R D.left D.right (w R) Δ=levelLaunch P m j (P.coeff j) (-1) R D.left D.right (w R) 0 := by
  classical
  let b := P.coeff j
  let B := b*(2-(g:ℝ))
  obtain ⟨v,u,lam,vp,vu,zeroV,atU,sign,center,_,direct⟩ := first_variation_match gm exps gap nz cp
  refine ⟨v,u,lam,vp,vu,zeroV,atU,?_⟩
  intro ρ rp
  have nzLam : lam≠0 := (mul_ne_zero_iff.mp sign.ne).2
  let J := jetVariation P m j v
  let f := fun w => B*jetVariation P m j u w
  have fc : Continuous f := continuous_const.mul (jetVariation_continuous P m j u)
  have neg : f (lam,0)<0 := by
    simpa only [f,B,b,jetVariation_axis (by omega : 2 ≤ m) jo nz high (vp.trans vu).le] using direct
  let e := -f (lam,0)/2
  have ep : 0<e := half_pos (neg_pos.mpr neg)
  have openAt : f (lam,0)< -e := by dsimp [e]; linarith only [neg]
  obtain ⟨r,rr,good⟩ := Metric.eventually_nhds_iff.mp (fc.continuousAt.eventually_lt continuousAt_const openAt)
  let width := min (min r ρ) |lam|/2
  have widthP : 0<width := half_pos (lt_min (lt_min rr rp) (abs_pos.mpr nzLam))
  have short := half_lt_self (lt_min (lt_min rr rp) (abs_pos.mpr nzLam))
  have wr : width<r := short.trans_le ((min_le_left ..).trans (min_le_left ..))
  have wρ : width<ρ := short.trans_le ((min_le_left ..).trans (min_le_right ..))
  have wL : width < |lam| := short.trans_le (min_le_right ..)
  let lo := lam-width
  let hi := lam+width
  have low : lo<lam := sub_lt_self _ widthP
  have upper : lam<hi := lt_add_of_pos_right _ widthP
  have vmono := variation_strictMono gm exps gap cp b vp
  have axis (z : ℝ) : J (z,0)=variation m j P.leadingCoeff b z v := jetVariation_axis (by omega) jo nz high vp.le z
  have left : J (lo,0)<0 := (axis lo).trans_lt ((vmono low).trans_eq center)
  have right : 0<J (hi,0) := center.symm.trans_lt ((vmono upper).trans_eq (axis hi).symm)
  obtain ⟨d,hd,vMargin,mp,leftFace,rightFace⟩ := two_faces J (jetVariation_continuous ..) left right widthP
  have jp : 1<j := by rcases gap with rfl|rfl <;> omega
  have jm : j < m := by rcases gap with rfl|rfl <;> omega
  let box := Ioo lo hi ×ˢ Ioo (-d) d
  have roots := double_match_rectangle degree (by omega) jm jp even jo cp nz high zero focus Δ hp D vp zeroV
    (low.trans upper) hd.1 mp leftFace rightFace
  let root := fun (R : ℝ) (w : ℝ×ℝ) => w∈box ∧
    referenceHeight P m j b R H 1 w=referenceHeight P m j b R H (-1) w ∧
    levelLaunch P m j b 1 R D.left D.right w Δ=levelLaunch P m j b (-1) R D.left D.right w 0
  let w := fun R => if h : ∃ w, root R w then h.choose else (lam,0)
  let M := |lam|+ρ+1
  refine ⟨M,by dsimp [M]; positivity,e,ep,w,?_⟩
  filter_upwards [roots] with R existsW
  change ∃ w, root R w at existsW
  have hit : root R (w R) := by simpa only [w,dite_eq_left existsW] using existsW.choose_spec
  obtain ⟨hw,hRef,hMatch⟩ := hit
  have hor : |(w R).1-lam|<width := abs_lt.mpr ⟨by linarith only [hw.1.1],by linarith only [hw.1.2]⟩
  have ver : |(w R).2|<d := abs_lt.mpr hw.2
  have distance : dist (w R) (lam,0)<r := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero]; exact max_lt (hor.trans wr) (ver.trans (hd.2.trans wr))
  have loc : |(w R).1|≤M := by
    have triangle := abs_sub_le (w R).1 lam 0
    simp only [sub_zero] at triangle; dsimp only [M]; linarith only [triangle,hor,wρ]
  have vert : |(w R).2|<ρ := ver.trans (hd.2.trans wρ)
  refine ⟨⟨abs_le.mp loc,abs_le.mp (vert.le.trans (by dsimp only [M]; linarith only [abs_nonneg lam]))⟩,hor.trans wρ,vert,?_,
    (good distance).le,hRef,hMatch⟩
  intro eq
  rw [eq,zero_sub,abs_neg] at hor
  exact wL.not_gt hor

end ClassicalLienard.Cap

