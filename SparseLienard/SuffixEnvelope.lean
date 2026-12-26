module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.Potential
public import SparseLienard.Envelope

public section

/-! The running minimum and maximum on each actual finite half-trajectory.
At radius r the squared error is bounded by ε(Rturn²−r²). -/

noncomputable section
namespace SparseLienard
open Set Polynomial Hilbert16Target

theorem HalfFlight.inward_suffix {P : ℝ[X]} {ε σ h b T t : ℝ} (H : HalfFlight (field P ε) σ h b)
    (he : 0 < ε) (unit : σ*σ=1) (zero : P.eval 0 = 0) (Tmem : T ∈ Ioo 0 H.time)
    (turn : H.path T 1 = P.eval (H.path T 0)) (ht : t ∈ Icc T H.time) :
    let r := fun u => σ*H.path u 0
    let q := fun x => P.eval (σ*x)
    ∃ x ∈ Icc (r t) (r T), (∀ v ∈ Icc (r t) (r T), q x ≤ q v) ∧
      0 ≤ q x-H.path t 1 ∧ (q x-H.path t 1)^2 ≤ ε*((r T)^2-(r t)^2) := by
  let r := fun u => σ*H.path u 0
  let q := fun x => P.eval (σ*x)
  let y := fun u => H.path u 1
  have qval (s : ℝ) : q (r s) = P.eval (H.path s 0) := by simp [q,r,← mul_assoc,unit]
  let J := Icc T t
  let I := Icc 0 H.time
  have sub : J ⊆ I := Icc_subset_Icc Tmem.1.le ht.2
  have rcont : ContinuousOn r I := continuousOn_const.mul
    ((continuous_apply 0).comp_continuousOn H.solves.continuousOn)
  have yc : ContinuousOn y I := (continuous_apply 1).comp_continuousOn H.solves.continuousOn
  have qc : Continuous q := P.continuous.comp (continuous_const.mul continuous_id)
  have ydec := (H.ordinate_strictAnti he).antitoneOn
  obtain ⟨v,_,_,signs⟩ := H.unique_turn zero he
  have eq := ((signs T ⟨Tmem.1.le,Tmem.2.le⟩).2.2).mp (sub_eq_zero.mpr turn)
  subst v
  have lower (s : ℝ) (hs : s ∈ J) : y s ≤ q (r s) := by
    rw [qval]
    exact le_of_not_gt (fun contra => hs.1.not_gt ((signs s (sub hs)).1.mp (sub_pos.mpr contra)))
  have dec : AntitoneOn r J := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (rcont.mono sub)
      (f' := fun s => y s-P.eval (H.path s 0))
    · intro s hs
      rw [interior_Icc] at hs
      exact (H.radial_velocity unit ⟨Tmem.1.trans hs.1,hs.2.trans_le ht.2⟩).hasDerivWithinAt
    · intro s hs
      have le := lower s (interior_subset hs)
      rwa [qval,← sub_nonpos] at le
  have left : T ∈ J := left_mem_Icc.mpr ht.1
  have right : t ∈ J := right_mem_Icc.mpr ht.1
  have ord := dec left right ht.1
  let K := Icc (r t) (r T)
  have range (s : ℝ) (hs : s ∈ J) : r s ∈ K := ⟨dec hs right hs.2,dec left hs hs.1⟩
  obtain ⟨x,hx,minimal⟩ := (isCompact_Icc (a := r t) (b := r T)).exists_isMinOn
    (nonempty_Icc.mpr ord) qc.continuousOn
  have best := isMinOn_iff.mp minimal
  obtain ⟨a,ha,hit⟩ := intermediate_value_Icc' ht.1 (rcont.mono sub) hx
  have yt : y t ≤ q x := (ydec (sub ha) (sub right) ha.2).trans ((lower a ha).trans_eq (congrArg q hit))
  have yT : q x ≤ y T := (best _ (range T left)).trans_eq ((qval T).trans turn.symm)
  obtain ⟨s,hs,meet⟩ := intermediate_value_Icc' ht.1 (yc.mono sub) ⟨yt,yT⟩
  let E := fun u => (y u-q x)^2+ε*(r u)^2
  have energy : AntitoneOn E J := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      ((((yc.mono sub).sub continuousOn_const).pow 2).add (continuousOn_const.mul ((rcont.mono sub).pow 2)))
      (f' := fun u => 2*ε*r u*(q x-q (r u)))
    · intro u hu
      rw [interior_Icc] at hu
      have inside : u ∈ Ioo 0 H.time := ⟨Tmem.1.trans hu.1,hu.2.trans_le ht.2⟩
      have dy := hasDerivAt_pi.mp ((H.solves u ⟨inside.1.le,inside.2.le⟩).hasDerivAt
        (Icc_mem_nhds inside.1 inside.2)) 1
      have dr := H.radial_velocity unit inside
      convert! (((dy.sub_const (q x)).pow 2).add ((dr.pow 2).const_mul ε)).hasDerivWithinAt using 1
      simp [r,q,← mul_assoc,unit]; ring
    · intro u hu
      rw [interior_Icc] at hu
      have pos := H.side u ⟨Tmem.1.trans hu.1,hu.2.trans_le ht.2⟩
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) pos.le)
        (sub_nonpos.mpr (best _ (range u ⟨hu.1.le,hu.2.le⟩)))
  have bound := energy hs right hs.2
  dsimp only [E] at bound
  rw [meet,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add] at bound
  have nonneg : 0 ≤ r s := by
    rcases (sub hs).2.eq_or_lt with e|l
    · simp [r,e,H.finish]
    exact (H.side _ ⟨Tmem.1.trans_le hs.1,l⟩).le
  have sq := pow_le_pow_left₀ nonneg (range s hs).2 2
  refine ⟨x,hx,best,sub_nonneg.mpr yt,?_⟩
  change (q x-y t)^2 ≤ _
  nlinarith only [bound,mul_le_mul_of_nonneg_left sq he.le]

theorem HalfFlight.outward_suffix {P : ℝ[X]} {ε σ h b T t : ℝ} (H : HalfFlight (field P ε) σ h b)
    (he : 0 < ε) (unit : σ*σ=1) (zero : P.eval 0 = 0) (Tmem : T ∈ Ioo 0 H.time)
    (turn : H.path T 1 = P.eval (H.path T 0)) (ht : t ∈ Icc 0 T) :
    let r := fun u => σ*H.path u 0
    let q := fun x => P.eval (σ*x)
    ∃ x ∈ Icc (r t) (r T), (∀ v ∈ Icc (r t) (r T), q v ≤ q x) ∧
      0 ≤ H.path t 1-q x ∧ (H.path t 1-q x)^2 ≤ ε*((r T)^2-(r t)^2) := by
  obtain ⟨G,time,hx,hy⟩ := H.exists_flip_coordinates
  have tt : H.time-T ∈ Ioo 0 G.time := by rw [time]; exact ⟨sub_pos.mpr Tmem.2,sub_lt_self _ Tmem.1⟩
  have ts : H.time-t ∈ Icc (H.time-T) G.time := by rw [time]; constructor <;> linarith [ht.1,ht.2]
  have rev := G.inward_suffix he unit (by simp [zero]) tt (by simp [hx,hy,turn]) ts
  simpa only [hx,hy,sub_sub_cancel,eval_neg,neg_le_neg_iff,neg_sub_neg] using rev

end SparseLienard
