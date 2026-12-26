module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.DescendingMark

@[expose] public section

/-! Uniqueness of the upper intercept of an interior marked point. -/
noncomputable section
namespace SparseLienard
open Set Polynomial Hilbert16Target
attribute [local irreducible] field lowerHit turnPotential

theorem HalfFlight.same_upper_at_point {X σ a b h k t s}
    (F : HalfFlight X σ a b) (G : HalfFlight X σ h k) (ft : t∈Ioo 0 F.time) (gs : s∈Ioo 0 G.time)
    (meet : F.path t=G.path s) : a=h := by
  let T := min t s
  let V := fun z => (-σ) • fieldValue X z
  have smooth : ContDiff ℝ 1 V := ((Hilbert16.polynomialJacobian X).1.const_smul (-σ)).of_le (by simp)
  have rev {v w u} (J : HalfFlight X σ v w) (ju : u∈Ioo 0 J.time) (cut : T≤u) :
      IsIntegralCurveOn (fun x => J.path (u-x)) (fun _ => V) (Icc 0 T) := by
    have into : MapsTo (fun x => u-x) (Icc 0 T) (Icc 0 J.time) :=
      fun x hx => ⟨sub_nonneg.mpr (hx.2.trans cut),(sub_le_self u hx.1).trans ju.2.le⟩
    intro x hx
    have der := (J.solves _ (into hx)).scomp x ((hasDerivAt_id x).const_sub u).hasDerivWithinAt into
    simpa only [id_eq,neg_one_smul,Function.comp_def,V,neg_smul,one_smul] using der
  have f := rev F ft (min_le_left ..)
  have g := rev G gs (min_le_right ..)
  have eq := Hilbert16.continuousEndpointUniqueness univ V isOpen_univ smooth.contDiffOn (Icc 0 T)
    ordConnected_Icc 0 (show (0:ℝ)∈Icc 0 T from ⟨le_rfl,le_min ft.1.le gs.1.le⟩) _ _
    f.continuousOn g.continuousOn (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
    (fun x hx => (f x (interior_subset hx)).hasDerivAt (mem_interior_iff_mem_nhds.mp hx))
    (fun x hx => (g x (interior_subset hx)).hasDerivAt (mem_interior_iff_mem_nhds.mp hx)) (by simpa using meet)
  have last := eq (right_mem_Icc.mpr (le_min ft.1.le gs.1.le))
  change F.path (t-min t s)=G.path (s-min t s) at last
  rcases lt_trichotomy t s with lt|same|gt
  · rw [min_eq_left lt.le,sub_self,F.start] at last
    have pos := G.side (s-t) ⟨sub_pos.mpr lt,(sub_lt_self _ ft.1).trans gs.2⟩
    rw [← last,axis_x,mul_zero] at pos; exact False.elim (lt_irrefl _ pos)
  · subst s
    rw [min_self,sub_self,F.start,G.start] at last; exact axis_injective last
  · rw [min_eq_right gt.le,sub_self,G.start] at last
    have pos := F.side (t-s) ⟨sub_pos.mpr gt,(sub_lt_self _ gs.1).trans ft.2⟩
    rw [last,axis_x,mul_zero] at pos; exact False.elim (lt_irrefl _ pos)

def markedLaunch (P : ℝ[X]) (ε σ r : ℝ) := open Classical in
  if ex : ∃ h b, ∃ F : HalfFlight (field P ε) σ h b, ∃ t∈Ioo 0 F.time,
      σ*F.path t 0=r ∧ F.path t 1=P.eval (F.path t 0) then ex.choose else 0

theorem HalfFlight.markedLaunch_eq {P : ℝ[X]} {ε σ r h b t : ℝ} (F : HalfFlight (field P ε) σ h b)
    (sn : σ≠0) (inside : t∈Ioo 0 F.time) (radial : σ*F.path t 0=r) (turn : F.path t 1=P.eval (F.path t 0)) :
    markedLaunch P ε σ r=h := by
  classical
  have ex : ∃ u v, ∃ G : HalfFlight (field P ε) σ u v, ∃ q∈Ioo 0 G.time,
      σ*G.path q 0=r ∧ G.path q 1=P.eval (G.path q 0) := ⟨h,b,F,t,inside,radial,turn⟩
  rw [markedLaunch,dite_eq_left ex]
  obtain ⟨_,G,q,hq,atR,atTurn⟩ := ex.choose_spec
  have eq := mul_left_cancel₀ sn (atR.trans radial.symm)
  apply G.same_upper_at_point F hq inside
  ext i; fin_cases i
  · exact eq
  · exact atTurn.trans ((congrArg P.eval eq).trans turn.symm)

theorem DescendingMark.markedLaunch_eq {P ε σ H z} (S : DescendingMark P ε σ H z) (unit : σ*σ=1) :
    markedLaunch P ε σ z=S.upper := by
  have sn : σ≠0 := by rintro rfl; norm_num at unit
  have coord : σ*z=S.flight.path S.time 0 := (congrArg (σ*·) S.radial.symm).trans (by rw [← mul_assoc,unit,one_mul])
  exact S.flight.markedLaunch_eq sn S.inside S.radial (coord ▸ S.turning)

end SparseLienard
