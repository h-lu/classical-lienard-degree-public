module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.InwardRadius
public import SparseLienard.TurnResponse

@[expose] public section

/-! Upper ordinates of an actual half-flight in turning-potential coordinates.
The graph includes the axis launch and the singular turning endpoint. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology
attribute [local irreducible] field lowerHit turnPotential
set_option maxHeartbeats 650000

structure UpperTurnGraph (φ : ℝ → ℝ) (ε T h : ℝ) where
  ordinate : ℝ → ℝ
  positive : 0<T
  continuous : ContinuousOn ordinate (Icc 0 T)
  launch : ordinate 0=h
  turn : ordinate T=φ T
  above : ∀ u∈Ico 0 T, φ u<ordinate u
  equation : ∀ u∈Ioo 0 T, HasDerivAt ordinate (-ε/(ordinate u-φ u)) u

theorem HalfFlight.upper_turn_graph {P : ℝ[X]} {ε σ h b : ℝ} (F : HalfFlight (field P ε) σ h b)
    (ep : 0<ε) (unit : σ*σ=1) (zero : P.eval 0=0) {φ : ℝ → ℝ}
    (profile : ∀ x : ℝ, 0≤x → φ (x^2/2)=P.eval (σ*x)) :
    ∃ G : UpperTurnGraph φ ε (turnPotential P ε σ h) h, ∃ τ∈Ioo 0 F.time,
      F.path τ 1=P.eval (F.path τ 0) ∧ ∀ t∈Icc 0 τ, G.ordinate ((σ*F.path t 0)^2/2)=F.path t 1 := by
  obtain ⟨τ,inside,atTurn,signs⟩ := F.unique_turn zero ep
  let r := fun t => σ*F.path t 0
  let u := fun t => (r t)^2/2
  let y := fun t => F.path t 1
  let v := fun t => y t-P.eval (F.path t 0)
  let J := Icc 0 τ
  have sub : J⊆Icc 0 F.time := Icc_subset_Icc_right inside.2.le
  have rc : ContinuousOn r J := continuousOn_const.mul ((continuous_apply 0).comp_continuousOn (F.solves.continuousOn.mono sub))
  have uc : ContinuousOn u J := (rc.pow 2).div_const 2
  have yc : ContinuousOn y J := (continuous_apply 1).comp_continuousOn (F.solves.continuousOn.mono sub)
  have uz : u 0=0 := by simp [u,r,F.start]
  have rpos {t : ℝ} (ht : t∈Ioc 0 τ) : 0<r t := F.side t ⟨ht.1,ht.2.trans_lt inside.2⟩
  have rnn {t : ℝ} (ht : t∈J) : 0≤r t := by
    rcases ht.1.eq_or_lt with eq|lt
    · rw [← eq]; simp [r,F.start]
    · exact (rpos ⟨lt,ht.2⟩).le
  have vpos {t : ℝ} (ht : t∈Ico 0 τ) : 0<v t := ((signs t (sub ⟨ht.1,ht.2.le⟩)).1).mpr ht.2
  have du (t : ℝ) (ht : t∈Ioo 0 τ) : HasDerivAt u (r t*v t) t := by
    have d := F.radial_velocity unit ⟨ht.1,ht.2.trans inside.2⟩
    convert! (d.pow 2).div_const 2 using 1
    dsimp [r,v,y]; ring
  have inc : StrictMonoOn u J := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) uc (f' := fun t => r t*v t)
    · intro t ht; rw [interior_Icc] at ht; exact (du t ht).hasDerivWithinAt
    · intro t ht; rw [interior_Icc] at ht
      exact mul_pos (rpos ⟨ht.1,ht.2.le⟩) (vpos ⟨ht.1.le,ht.2⟩)
  have pτ := rpos (right_mem_Ioc.mpr inside.1)
  have up : 0<u τ := div_pos (sq_pos_of_pos pτ) (by norm_num)
  have coord (t : ℝ) (ht : t∈J) : φ (u t)=P.eval (F.path t 0) := by
    rw [show u t=(r t)^2/2 from rfl,profile _ (rnn ht)]
    simp only [r,← mul_assoc,unit,one_mul]
  obtain ⟨k,kc,inv,left⟩ := compact_coordinate_inverse inside.1 uc inc
  rw [uz] at inv
  have kt := left τ (right_mem_Icc.mpr inside.1.le)
  have kz := left 0 (left_mem_Icc.mpr inside.1.le)
  rw [uz] at kz
  let w := fun x => y (k x)
  have stop : turnPotential P ε σ h=u τ := by
    rw [F.turnPotential_eq ep zero inside (sub_eq_zero.mp atTurn)]
    simp only [u,r,mul_pow,pow_two σ,unit,one_mul]
  rw [stop]
  refine ⟨⟨w,up,yc.comp kc.continuousOn (fun x hx => (inv x hx).1),?_,?_,?_,?_⟩,τ,inside,sub_eq_zero.mp atTurn,?_⟩
  · change y (k 0)=h; rw [kz]; exact congrFun F.start 1
  · change y (k (u τ))=φ (u τ)
    rw [kt,coord τ (right_mem_Icc.mpr inside.1.le)]; exact sub_eq_zero.mp atTurn
  · intro x hx
    obtain ⟨loc,eq⟩ := inv x ⟨hx.1,hx.2.le⟩
    have early : k x<τ := loc.2.lt_of_ne (fun same => hx.2.ne (eq ▸ congrArg u same))
    change φ x<y (k x)
    exact ((congrArg φ eq).symm.trans (coord _ loc)).trans_lt (sub_pos.mp (vpos ⟨loc.1,early⟩))
  · intro x hx
    obtain ⟨loc,eq⟩ := inv x ⟨hx.1.le,hx.2.le⟩
    have early : k x<τ := loc.2.lt_of_ne (fun same => hx.2.ne (eq ▸ congrArg u same))
    have start : 0<k x := loc.1.lt_of_ne (fun same => hx.1.ne (uz.symm.trans ((congrArg u same).trans eq)))
    have tm : k x∈Ioo 0 F.time := ⟨start,early.trans inside.2⟩
    have rp := rpos (t := k x) ⟨start,early.le⟩
    have vp := vpos (t := k x) ⟨start.le,early⟩
    have dk := HasDerivAt.of_local_left_inverse kc.continuousAt (du (k x) ⟨start,early⟩) (mul_pos rp vp).ne'
      (mem_of_superset (Icc_mem_nhds hx.1 hx.2) (fun s hs => (inv s hs).2))
    have dy : HasDerivAt y (-ε*r (k x)) (k x) := by
      have raw := hasDerivAt_pi.mp ((F.solves _ ⟨tm.1.le,tm.2.le⟩).hasDerivAt (Icc_mem_nhds tm.1 tm.2)) 1
      convert! raw using 1
      simp only [Pi.smul_apply,smul_eq_mul,field_y,r]; ring
    have profileAt : φ x=P.eval (F.path (k x) 0) := (congrArg φ eq).symm.trans (coord _ loc)
    convert! dy.comp x dk using 1
    rw [profileAt]; change -ε/v (k x)=_
    field_simp [rp.ne',vp.ne']
  · intro t ht; change y (k (u t))=y t; rw [left t ht]

end SparseLienard
