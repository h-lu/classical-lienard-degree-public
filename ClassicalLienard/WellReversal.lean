module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.WellSamples

@[expose] public section

noncomputable section
namespace ClassicalLienard.Well
open Set Filter
open scoped Topology

/-- The minus-side minimum jumps to the unique inner landing r. Above
the maximum the retained primitive omits exactly the interval [r,q]. -/
def retained (m : ℕ) (a r q v : ℝ) :=
  actionPrimitive m (-a) r + (actionPrimitive m (-a) v-actionPrimitive m (-a) q)

theorem retained_integrals {m : ℕ} (hm : 2 ≤ m) (a r q v : ℝ) :
    retained m a r q v = (∫ t in (0:ℝ)..r, (deriv (model m (-a)) t)^2/t) +
      ∫ t in q..v, (deriv (model m (-a)) t)^2/t := by
  rw [retained,primitive_difference hm,primitive_eq hm]

/-- All three comparisons in Lemma 4.2 for the same parameter, including
the regularity of the selected levels and the sign at every negative ordinate. -/
structure Reversal (m : ℕ) (a : ℝ) where
  p : ℝ
  q : ℝ
  landing : ℝ
  Y₁ : ℝ
  Y₂ : ℝ
  Y₃ : ℝ
  plus : Fin 3 → ℝ
  minus : Fin 3 → ℝ
  folds : 0 < landing ∧ landing < p ∧ p < q
  factor : ∀ z, bend m (-a) z = ((m:ℝ)+2)*(z-p)*(z-q)
  lands : model m (-a) landing = model m (-a) q
  levels : 0 < Y₁ ∧ Y₁ < model m (-a) q ∧ model m (-a) q < model m (-a) p ∧
    model m (-a) p < Y₂ ∧ Y₂ < Y₃
  plus_positive : ∀ i, 0 < plus i
  minus_entries : 0 < minus 0 ∧ minus 0 < landing ∧ q < minus 1 ∧ q < minus 2
  entries : ∀ i, model m a (plus i) = ![Y₁,Y₂,Y₃] i ∧ model m (-a) (minus i) = ![Y₁,Y₂,Y₃] i
  transverse : ∀ i, 0 < deriv (model m a) (plus i) ∧ 0 < deriv (model m (-a)) (minus i)
  small : actionPrimitive m (-a) (minus 0) < actionPrimitive m a (plus 0)
  middle : actionPrimitive m a (plus 1) < retained m a landing q (minus 1)
  large : retained m a landing q (minus 2) < actionPrimitive m a (plus 2)
  mass : ∀ w > 0, (∫ z in Ioi (0:ℝ), z*((w+model m a z)⁻¹-(w+model m (-a) z)⁻¹)) < 0

theorem retained_action_reversal {d : ℕ} (hd : 4 ≤ d) :
    ∃ a ∈ Ioo (0:ℝ) 2, Nonempty (Reversal (2*d) a) := by
  let m := 2*d
  have hm : 2 ≤ m := by dsimp [m]; omega
  have mp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have below : ∀ᶠ a in 𝓝[<] (2:ℝ), a < 2 := self_mem_nhdsWithin
  obtain ⟨a,ah,ap,p,q,Y₂,u₂,v₂,pp,order,qv₂,u₂p,_,_,base,minpos,maxY₂,e₂,f₂,drop⟩ := (below.and (middle_level hd)).exists
  change ∀ z, bend m (-a) z=((m:ℝ)+2)*(z-p)*(z-q) at base
  let minus := model m (-a)
  have cont : Continuous minus := by unfold minus model; fun_prop
  have dr (z : ℝ) : deriv minus z=z^(m-1)*(((m:ℝ)+2)*(z-p)*(z-q)) := by
    rw [← base,(model_deriv (by omega) (-a) z).deriv]
  have posInner {z : ℝ} (zp : 0<z) (small : z<p) : 0 < deriv minus z := by
    rw [dr,mul_assoc ((m:ℝ)+2)]
    exact mul_pos (pow_pos zp _) (mul_pos (by positivity)
      (mul_pos_of_neg_of_neg (sub_neg.mpr small) (sub_neg.mpr (small.trans order))))
  have posOuter {z : ℝ} (far : q<z) : 0 < deriv minus z := by
    rw [dr]
    exact mul_pos (pow_pos (pp.trans (order.trans far)) _) (mul_pos
      (mul_pos (by positivity) (sub_pos.mpr (order.trans far))) (sub_pos.mpr far))
  have increase : StrictMonoOn minus (Icc 0 p) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) cont.continuousOn
    intro z hz; rw [interior_Icc] at hz; exact posInner hz.1 hz.2
  have decrease : StrictAntiOn minus (Icc p q) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) cont.continuousOn
    intro z hz; rw [interior_Icc] at hz; rw [dr]
    exact mul_neg_of_pos_of_neg (pow_pos (pp.trans hz.1) _)
      (mul_neg_of_pos_of_neg (mul_pos (by positivity) (sub_pos.mpr hz.1)) (sub_neg.mpr hz.2))
  have gap := decrease (left_mem_Icc.mpr order.le) (right_mem_Icc.mpr order.le) order
  change minus q < minus p at gap
  have start : minus 0=0 := by simp [minus,model,zero_pow (by omega : m≠0)]
  obtain ⟨r,rl,lands⟩ := intermediate_value_Icc pp.le cont.continuousOn
    (show minus q ∈ Icc (minus 0) (minus p) from ⟨by rw [start]; exact minpos.le,gap.le⟩)
  have rp := rl.1.lt_of_ne (by rintro rfl; linarith only [start,lands,minpos])
  have rp' := rl.2.lt_of_ne (by rintro rfl; exact gap.ne lands.symm)
  obtain ⟨Y₁,u₁,v₁,y₁pos,low,u₁pos,v₁loc,e₁,f₁,small⟩ := small_positive_action hm ap minpos rp
  obtain ⟨Y₃,u₃,v₃,high,u₃pos,qv₃,e₃,f₃,large⟩ := large_positive_action hm ap Y₂ q
  have primitive_mono : MonotoneOn (actionPrimitive m (-a)) (Ici 0) := by
    intro x hx y _ le
    apply sub_nonneg.mp
    rw [primitive_difference hm]
    exact intervalIntegral.integral_nonneg le (fun z hz => div_nonneg (sq_nonneg _) (hx.trans hz.1))
  have nonneg : 0 ≤ actionPrimitive m (-a) r := by
    simpa only [actionPrimitive,intervalIntegral.integral_same] using
      primitive_mono (self_mem_Ici (a:=(0:ℝ))) rp.le rp.le
  have deletion := primitive_mono rp.le (pp.trans order).le (rp'.trans order).le
  have d₂ : actionPrimitive m a u₂ < actionPrimitive m (-a) v₂ - actionPrimitive m (-a) q := by
    rwa [primitive_difference hm,primitive_eq hm]
  have d₃ : actionPrimitive m (-a) v₃ < actionPrimitive m a u₃ := by rwa [primitive_eq hm,primitive_eq hm]
  have pl (x : ℝ) (xp : 0<x) : 0 < deriv (model m a) x := by
    rw [(model_deriv (by omega) a x).deriv]; unfold bend; positivity
  refine ⟨a,⟨ap,ah⟩,⟨{
    p := p, q := q, landing := r, Y₁ := Y₁, Y₂ := Y₂, Y₃ := Y₃,
    plus := ![u₁,u₂,u₃], minus := ![v₁,v₂,v₃], folds := ⟨rp,rp',order⟩,factor := base, lands := lands,
    levels := ⟨y₁pos,low,gap,maxY₂,high⟩,
    plus_positive := ?_, minus_entries := ⟨v₁loc.1,v₁loc.2,qv₂,qv₃⟩, entries := ?_, transverse := ?_,
    small := ?_, middle := ?_, large := ?_, mass := fun w wp => negative_mass (by omega : 2 < 2*d) ap ah wp }⟩⟩
  · intro i; fin_cases i <;> first | exact u₁pos | exact u₂p | exact u₃pos
  · intro i; fin_cases i <;> first | exact ⟨e₁,f₁⟩ | exact ⟨e₂,f₂⟩ | exact ⟨e₃,f₃⟩
  · intro i; fin_cases i
    · exact ⟨pl _ u₁pos,posInner v₁loc.1 (v₁loc.2.trans rp')⟩
    · exact ⟨pl _ u₂p,posOuter qv₂⟩
    · exact ⟨pl _ u₃pos,posOuter qv₃⟩
  · change actionPrimitive m (-a) v₁ < actionPrimitive m a u₁
    rwa [primitive_eq hm,primitive_eq hm]
  · change actionPrimitive m a u₂ < actionPrimitive m (-a) r+(actionPrimitive m (-a) v₂-actionPrimitive m (-a) q)
    linarith only [d₂,nonneg]
  · change actionPrimitive m (-a) r+(actionPrimitive m (-a) v₃-actionPrimitive m (-a) q)<actionPrimitive m a u₃
    linarith only [deletion,d₃]

end ClassicalLienard.Well
