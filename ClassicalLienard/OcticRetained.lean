module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.OcticHigh
public import ClassicalLienard.OcticLanding

@[expose] public section

noncomputable section
namespace ClassicalLienard.Octic
open Polynomial Set Filter
open scoped Topology

theorem unique_level_above {P : ℝ[X]} {h : ℝ} (start : P.eval 0<h)
    (critical : ∀ z>0, P.derivative.eval z=0 → P.eval z<h)
    {x y : ℝ} (xp : 0<x) (yp : 0<y) (xx : P.eval x=h) (yy : P.eval y=h) : x=y := by
  have ordered {a b : ℝ} (ap : 0<a) (ab : a<b) (aa : P.eval a=h) (bb : P.eval b=h) : False := by
    obtain ⟨v,hv,best⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=b)).exists_isMaxOn
      (nonempty_Icc.mpr (ap.trans ab).le) P.continuous.continuousOn
    have high : h ≤ P.eval v := aa ▸ best ⟨ap.le,ab.le⟩
    have vp : 0<v := hv.1.lt_of_ne (by rintro rfl; exact high.not_gt start)
    rcases hv.2.eq_or_lt with rfl|vb
    · have ca : IsMaxOn P.eval (Icc 0 v) a := fun z hz => (best hz).trans_eq (bb.trans aa.symm)
      exact (critical a ap ((P.hasDerivAt a).deriv.symm.trans (ca.isLocalMax (Icc_mem_nhds ap ab)).deriv_eq_zero)).ne aa
    · exact high.not_gt (critical v vp ((P.hasDerivAt v).deriv.symm.trans (best.isLocalMax (Icc_mem_nhds vp vb)).deriv_eq_zero))
  rcases lt_trichotomy x y with lt|eq|gt
  · exact (ordered xp lt xx yy).elim
  · exact eq
  · exact (ordered yp gt yy xx).elim

/-- Below every critical value the positive level also has at most one
root, provided the far endpoint lies above that level. -/
theorem unique_level_below {P : ℝ[X]} {h : ℝ} (grow : Tendsto P.eval atTop atTop)
    (critical : ∀ z>0, P.derivative.eval z=0 → h<P.eval z)
    {x y : ℝ} (xp : 0<x) (yp : 0<y) (xx : P.eval x=h) (yy : P.eval y=h) : x=y := by
  have ordered {a b : ℝ} (ap : 0<a) (ab : a<b) (aa : P.eval a=h) (bb : P.eval b=h) : False := by
    obtain ⟨R,br,farHigh⟩ := ((eventually_gt_atTop b).and (grow.eventually_gt_atTop h)).exists
    obtain ⟨v,hv,best⟩ := (isCompact_Icc (a:=a) (b:=R)).exists_isMinOn
      (nonempty_Icc.mpr (ab.trans br).le) P.continuous.continuousOn
    have low : P.eval v≤h := (best ⟨ab.le,br.le⟩).trans_eq bb
    have vr : v<R := hv.2.lt_of_ne (by rintro rfl; exact low.not_gt farHigh)
    rcases hv.1.eq_or_lt with rfl|av
    · have cb : IsMinOn P.eval (Icc a R) b := fun z hz => (bb.trans aa.symm).le.trans (best hz)
      exact (critical b (ap.trans ab) ((P.hasDerivAt b).deriv.symm.trans (cb.isLocalMin (Icc_mem_nhds ab br)).deriv_eq_zero)).ne bb.symm
    · exact low.not_gt (critical v (ap.trans av) ((P.hasDerivAt v).deriv.symm.trans (best.isLocalMin (Icc_mem_nhds av vr)).deriv_eq_zero))
  rcases lt_trichotomy x y with lt|eq|gt
  · exact (ordered xp lt xx yy).elim
  · exact eq
  · exact (ordered yp gt yy xx).elim

def largestEntry (P : ℝ[X]) (Y : ℝ) := sSup {z : ℝ | 0<z ∧ P.eval z=Y}

theorem largestEntry_eq {P : ℝ[X]} {Y x : ℝ} (xp : 0<x) (hit : P.eval x=Y)
    (unique : ∀ z>0, P.eval z=Y → z=x) : largestEntry P Y=x := by
  have eq : {z : ℝ | 0<z ∧ P.eval z=Y}={x} := Set.ext fun z =>
    ⟨fun h => unique z h.1 h.2,fun e => (show z=x from e) ▸ ⟨xp,hit⟩⟩
  simp [largestEntry,eq]

private theorem high_is_largest {s : ℝ} (side : s=1 ∨ s= -1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x>0, (sideProfile s t).eval x=33 → largestEntry (sideProfile s t) 33=x := by
  obtain ⟨p,q,_,_,pv,qv,_,_,_,_,folds⟩ := all_folds side
  filter_upwards [folds,(pv.eventually_lt_const (by norm_num : (3/32:ℝ)<33)).filter_mono nhdsWithin_le_nhds,
    (qv.eventually_lt_const (by norm_num : (3/32:ℝ)<33)).filter_mono nhdsWithin_le_nhds]
    with t fold pLow qLow x xp hit
  apply largestEntry_eq xp hit
  intro z zp zh
  apply unique_level_above (P:=sideProfile s t) _ _ zp xp zh hit
  · rw [(side_germ s t).1]; norm_num
  · intro r rp crit
    rcases (fold.2.2.2.2 r rp).mp crit with rfl|rfl
    · exact pLow
    · exact qLow

def deletion (P : ℝ[X]) (r q : ℝ) := ∫ z in r..q,P.derivative.eval z^2/z

/-- Both physical prefix integrals at 33 end at the largest positive
root of the true octic profile. -/
theorem high_largest_comparison :
    Tendsto (fun t : ℝ => (prefixAction (sideProfile 1 t) (largestEntry (sideProfile 1 t) 33)-
      prefixAction (sideProfile (-1) t) (largestEntry (sideProfile (-1) t) 33))/t^2)
      (𝓝[>] 0) (𝓝 (3888:ℝ)) := by
  obtain ⟨u,v,ul,vl,hits,compare⟩ := high_prefix_comparison
  apply compare.congr'
  filter_upwards [hits.filter_mono nhdsWithin_le_nhds,
    (ul.eventually_const_lt (by norm_num : (0:ℝ)<2)).filter_mono nhdsWithin_le_nhds,
    (vl.eventually_const_lt (by norm_num : (0:ℝ)<2)).filter_mono nhdsWithin_le_nhds,
    high_is_largest (.inl rfl),high_is_largest (.inr rfl)] with t hit uPos vPos pu qv
  rw [pu _ uPos hit.1,qv _ vPos hit.2.1]

theorem deletion_lower_order {f : ℝ → ℝ} {A : ℝ} (lim : Tendsto (fun t : ℝ => f t/(9*t^5)) (𝓝[>] 0) (𝓝 A)) :
    Tendsto (fun t => f t/t^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have id0 : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have product := ((id0.pow 3).const_mul 9).mul lim
  simp only [zero_pow (by decide : 3≠0),mul_zero,zero_mul] at product
  apply product.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have pos : 0<t := ht
  change 9*t^3*(f t/(9*t^5))=f t/t^2
  field_simp

end ClassicalLienard.Octic
