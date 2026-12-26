module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.Calibration

@[expose] public section

noncomputable section
namespace ClassicalLienard.Cap
open Set Filter
open scoped Topology

def crest (m : ℕ) (c z : ℝ) := c*z^m*(1-(m:ℝ)/(m+2)*z^2)
def slope (m : ℕ) (c z : ℝ) := (m:ℝ)*c*z^(m-2)*(1-z^2)
def skew (j : ℕ) (b lam z : ℝ) := (b*z^j+lam*z^(j+2))*(1-z^2)
def variation (m j : ℕ) (c b lam v : ℝ) :=
  ∫ z in (1:ℝ)..v, slope m c z*deriv (skew j b lam) z - deriv (slope m c) z*skew j b lam z

theorem crest_deriv {m : ℕ} (hm : 2 ≤ m) (c z : ℝ) :
    HasDerivAt (crest m c) (z*slope m c z) z := by
  have p₁ : z^(m-1)=z^(m-2)*z := by rw [← pow_succ,show m-2+1=m-1 by omega]
  have p₂ : z^m=z^(m-2)*z^2 := by rw [← pow_add,Nat.sub_add_cancel hm]
  convert! ((hasDerivAt_pow m z).const_mul c).mul
    ((hasDerivAt_const z (1:ℝ)).sub ((hasDerivAt_pow 2 z).const_mul ((m:ℝ)/(m+2)))) using 1
  simp only [slope,p₁,p₂,Pi.sub_apply]
  field_simp
  ring

theorem crest_geometry {m : ℕ} (hm : 2 ≤ m) {c : ℝ} (cp : 0 < c) :
    StrictMonoOn (crest m c) (Icc 0 1) ∧ StrictAntiOn (crest m c) (Ici 1) ∧
    crest m c 1 = 2*c/((m:ℝ)+2) ∧
    ∀ h < 2*c/((m:ℝ)+2), ∃! v : ℝ, 1 < v ∧ crest m c v=h := by
  have cont : Continuous (crest m c) := by unfold crest; fun_prop
  have dm : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have inc : StrictMonoOn (crest m c) (Icc 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) cont.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    rw [(crest_deriv hm c x).deriv]
    exact mul_pos hx.1 (mul_pos (mul_pos (mul_pos dm cp) (pow_pos hx.1 _))
      (sub_pos.mpr (pow_lt_one₀ hx.1.le hx.2 (by decide))))
  have dec : StrictAntiOn (crest m c) (Ici 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici ..) cont.continuousOn
    intro x hx
    rw [interior_Ici] at hx
    have gt : 1 < x := hx
    rw [(crest_deriv hm c x).deriv]
    exact mul_neg_of_pos_of_neg (zero_lt_one.trans gt) (mul_neg_of_pos_of_neg
      (mul_pos (mul_pos dm cp) (pow_pos (zero_lt_one.trans gt) _))
      (sub_neg.mpr (one_lt_pow₀ gt (by decide))))
  have peak : crest m c 1=2*c/((m:ℝ)+2) := by simp only [crest,one_pow,mul_one]; field_simp; ring
  refine ⟨inc,dec,peak,fun h hh => ?_⟩
  have coeff : 0 < (m:ℝ)/(m+2) := by positivity
  have fall := (tendsto_pow_atTop (by decide : 2 ≠ 0) (α := ℝ)).const_mul_atTop_of_neg (neg_lt_zero.mpr coeff)
  have limit : Tendsto (crest m c) atTop atBot := by
    have L := ((tendsto_pow_atTop (by omega : m ≠ 0)).const_mul_atTop cp).atTop_mul_atBot₀
      (tendsto_atBot_add_const_left atTop (1:ℝ) fall)
    change Tendsto (fun z : ℝ => c*z^m*(1-(m:ℝ)/(m+2)*z^2)) atTop atBot
    simpa only [sub_eq_add_neg,neg_mul] using L
  obtain ⟨z,zp,zh⟩ := ((eventually_gt_atTop (1:ℝ)).and (limit.eventually_lt_atBot h)).exists
  obtain ⟨v,loc,root⟩ := intermediate_value_Icc' zp.le cont.continuousOn ⟨zh.le,peak ▸ hh.le⟩
  have above := loc.1.lt_of_ne (by rintro rfl; linarith only [peak,root,hh])
  exact ⟨v,⟨above,root⟩,fun u hu => dec.injOn hu.1.le above.le (hu.2.trans root.symm)⟩

/-- The factors arising from differentiating (1-z²) cancel in the Wronskian. -/
private theorem power_wronskian {m j : ℕ} (hm : 3 ≤ m) (hj : 1 ≤ j) (c b lam z : ℝ) :
    slope m c z*deriv (skew j b lam) z - deriv (slope m c) z * skew j b lam z =
      (m:ℝ)*c*z^(m+j-3)*(1-z^2)^2*
        (b*((j:ℝ)-((m:ℝ)-2))+((j:ℝ)+2-((m:ℝ)-2))*lam*z^2) := by
  let k := m-2
  have hk : 0 < k := by dsimp [k]; omega
  have db := (hasDerivAt_const z (1:ℝ)).sub (hasDerivAt_pow 2 z)
  have ds := (((hasDerivAt_pow k z).const_mul ((m:ℝ)*c)).mul db).deriv
  have dg := ((((hasDerivAt_pow j z).const_mul b).add ((hasDerivAt_pow (j+2) z).const_mul lam)).mul db).deriv
  change deriv (slope m c) z = _ at ds
  change deriv (skew j b lam) z = _ at dg
  rw [dg,ds]
  have a₁ : z^k=z^(k-1)*z := by rw [← pow_succ,Nat.sub_add_cancel hk]
  have a₂ : z^j=z^(j-1)*z := by rw [← pow_succ,Nat.sub_add_cancel hj]
  have a₃ : z^(j+2-1)=z^(j-1)*z^2 := by rw [← pow_add,show j-1+2=j+2-1 by omega]
  have a₄ : z^(j+2)=z^(j-1)*z^3 := by rw [← pow_add,show j-1+3=j+2 by omega]
  have a₅ : z^(m+j-3)=z^(k-1)*z^(j-1)*z := by rw [← pow_add,← pow_succ]; congr 1; dsimp [k]; omega
  have castK : (k:ℝ)=(m:ℝ)-2 := Nat.cast_sub (by omega)
  simp only [slope,skew,← show k=m-2 from rfl,a₁,a₂,a₃,a₄,a₅,castK,Nat.cast_add,Nat.cast_ofNat,Pi.add_apply,Pi.sub_apply]
  ring

theorem variation_eq {m j g : ℕ} (hm : 6 ≤ m) (exps : m=j+g) (gap : g=1 ∨ g=3)
    (c b lam v : ℝ) : variation m j c b lam v =
      exteriorVariation (exteriorWeight m g c) (b*(2-(g:ℝ))) (2-(g:ℝ)+2) lam v := by
  have gj : 1 ≤ j := by rcases gap with rfl|rfl <;> omega
  have deg : m+j-3=2*m-3-g := by omega
  have casts : (m:ℝ)=(j:ℝ)+(g:ℝ) := by exact_mod_cast exps
  unfold variation exteriorVariation
  apply intervalIntegral.integral_congr
  intro z _
  dsimp only
  rw [power_wronskian (m:=m) (by omega) gj,deg]
  unfold exteriorWeight
  rw [casts]
  ring

/-- The zero-level radius and the direct negative launch belong to the same
falling branch. The calibrated integral here uses the actual two profiles. -/
theorem first_variation_match {m j g : ℕ} (hm : 6 ≤ m) (exps : m=j+g) (gap : g=1 ∨ g=3)
    {b c : ℝ} (nz : b ≠ 0) (cp : 0 < c) :
    ∃ v u lam : ℝ, 1 < v ∧ v < u ∧ crest m c v=0 ∧ crest m c u= -(1/2) ∧
      (b*(2-(g:ℝ)))*lam < 0 ∧ variation m j c b lam v=0 ∧
      (∀ a, variation m j c b a v=0 → a=lam) ∧ (b*(2-(g:ℝ)))*variation m j c b lam u < 0 := by
  obtain ⟨_,dec,_,roots⟩ := crest_geometry (by omega : 2 ≤ m) cp
  have peak : 0 < 2*c/((m:ℝ)+2) := by positivity
  obtain ⟨v,⟨vp,hv⟩,_⟩ := roots 0 peak
  obtain ⟨u,⟨up,hu⟩,_⟩ := roots (-(1/2)) (by linarith)
  have vu : v<u := by
    by_contra! opposite
    have := dec.antitoneOn up.le vp.le opposite
    linarith only [this,hv,hu]
  obtain ⟨lam,sign,zero,unique,direct⟩ := classical_exterior_calibration hm gap nz cp vp
  simp only [variation_eq hm exps gap]
  exact ⟨v,u,lam,vp,vu,hv,hu,sign,zero,unique,direct u vu⟩

end ClassicalLienard.Cap
