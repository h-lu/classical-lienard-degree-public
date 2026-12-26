module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.SmoothPolynomialFamily

@[expose] public section

/-! Persistence of the dominating crest of a polynomial on a fixed compact
cut. No control of the derivative at the axis is needed. -/
noncomputable section
namespace SparseLienard
open Set Polynomial Filter
open scoped Topology

structure RegularCrest (P : ℝ[X]) (l C : ℝ) where
  radius : ℝ
  pos : 0<radius
  before : radius<l
  maximum : ∀ x∈Icc 0 C, P.eval x≤P.eval radius
  critical : P.derivative.eval radius=0
  curvature : P.derivative.derivative.eval radius<0
  descent : ∀ x∈Ioc radius C, P.derivative.eval x<0

theorem RegularCrest.strictAntiOn {P : ℝ[X]} {l C : ℝ} (G : RegularCrest P l C) :
    StrictAntiOn P.eval (Icc G.radius C) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) P.continuous.continuousOn
  rw [interior_Icc]
  exact fun x hx => (P.hasDerivAt x).deriv ▸ G.descent x ⟨hx.1,hx.2.le⟩

theorem compact_regular_crest {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {K : Set A} (compact : IsCompact K) {F : ℝ × A → ℝ[X]} (sm : SmoothPoly F)
    {E : ℝ[X]} (base : ∀ w, F (0,w)=E) {p l C : ℝ} (pp : 0<p) (pl : p<l) (lC : l<C)
    (peak : ∀ x∈Icc 0 C, x≠p → E.eval x<E.eval p) (bend : E.derivative.derivative.eval p<0)
    (fall : ∀ x∈Ioc p C, E.derivative.eval x<0) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ w∈K, Nonempty (RegularCrest (F (t,w)) l C) := by
  have near : {x : ℝ | x∈Ioo 0 l ∧ E.derivative.derivative.eval x<0}∈𝓝 p :=
    inter_mem (Ioo_mem_nhds pp pl) (E.derivative.derivative.continuous.continuousAt.eventually_lt continuousAt_const bend)
  obtain ⟨a,b,hp,nh,region⟩ := exists_Icc_mem_subset_of_mem_nhds near
  have ab : p∈Ioo a b := by rwa [← interior_Icc,mem_interior_iff_mem_nhds]
  have ap := (region (left_mem_Icc.mpr (hp.1.trans hp.2))).1.1
  have bl := (region (right_mem_Icc.mpr (hp.1.trans hp.2))).1.2
  have into : Continuous (fun z : ℝ × A × ℝ => ((z.1,z.2.1),z.2.2)) := by fun_prop
  have val := sm.eval.continuous.comp into
  have first := sm.derivPoly.eval.continuous.comp into
  have second := sm.derivPoly.derivPoly.eval.continuous.comp into
  have crest : Continuous (fun z : ℝ × A × ℝ => (F (z.1,z.2.1)).eval p) :=
    sm.eval.continuous.comp (by fun_prop : Continuous (fun z : ℝ × A × ℝ => ((z.1,z.2.1),p)))
  have curv : ∀ᶠ t : ℝ in 𝓝 0, ∀ y∈K ×ˢ Icc a b, (F (t,y.1)).derivative.derivative.eval y.2<0 := by
    apply (compact.prod isCompact_Icc).eventually_forall_of_forall_eventually
    rintro ⟨w,x⟩ ⟨_,hx⟩
    exact second.continuousAt.eventually_lt continuousAt_const (by simpa only [Function.comp_apply,base] using (region hx).2)
  have neg : ∀ᶠ t : ℝ in 𝓝 0, ∀ y∈K ×ˢ Icc b C, (F (t,y.1)).derivative.eval y.2<0 := by
    apply (compact.prod isCompact_Icc).eventually_forall_of_forall_eventually
    rintro ⟨w,x⟩ ⟨_,hx⟩
    exact first.continuousAt.eventually_lt continuousAt_const (by simpa only [Function.comp_apply,base] using fall x ⟨ab.2.trans_le hx.1,hx.2⟩)
  have maxLoc : ∀ᶠ t : ℝ in 𝓝 0, ∀ y∈K ×ˢ Icc 0 C, y.2∈Ioo a b ∨ (F (t,y.1)).eval y.2<(F (t,y.1)).eval p := by
    apply (compact.prod isCompact_Icc).eventually_forall_of_forall_eventually
    rintro ⟨w,x⟩ ⟨_,hx⟩
    by_cases inside : x∈Ioo a b
    · have stays : ∀ᶠ z : ℝ × A × ℝ in 𝓝 (0,w,x), z.2.2∈Ioo a b :=
        (continuous_snd.comp continuous_snd).continuousAt (isOpen_Ioo.mem_nhds inside)
      exact stays.mono (fun _ h => Or.inl h)
    · have neq : x≠p := fun same => inside (same ▸ ab)
      exact (val.continuousAt.eventually_lt crest.continuousAt (by simpa only [Function.comp_apply,base] using peak x hx neq)).mono
        (fun _ h => Or.inr h)
  filter_upwards [curv,neg,maxLoc] with t bendT fallT peakT
  intro w hw
  let Q := F (t,w)
  have pc := pl.trans lC
  obtain ⟨r,hr,best⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (pp.trans pc).le) Q.continuous.continuousOn
  have loc := (peakT (w,r) ⟨hw,hr⟩).resolve_right (not_lt.mpr (best ⟨pp.le,pc.le⟩))
  have rpos := ap.trans loc.1
  have rlo := loc.2.trans bl
  have crit := (best.isLocalMax (Icc_mem_nhds rpos (rlo.trans lC))).deriv_eq_zero
  rw [(Q.hasDerivAt r).deriv] at crit
  refine ⟨⟨r,rpos,rlo,fun _ hx => best hx,crit,bendT (w,r) ⟨hw,loc.1.le,loc.2.le⟩,?_⟩⟩
  intro x hx
  rcases le_total b x with hi|lo
  · exact fallT (w,x) ⟨hw,hi,hx.2⟩
  · have anti : StrictAntiOn Q.derivative.eval (Icc a b) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) Q.derivative.continuous.continuousOn
      rw [interior_Icc]
      intro y hy
      rw [(Q.derivative.hasDerivAt y).deriv]
      exact bendT (w,y) ⟨hw,hy.1.le,hy.2.le⟩
    exact (anti ⟨loc.1.le,loc.2.le⟩ ⟨(loc.1.trans hx.1).le,lo⟩ hx.1).trans_eq crit

end SparseLienard
