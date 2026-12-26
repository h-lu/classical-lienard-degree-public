module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.InnerData
public import ClassicalLienard.CapTransfer

public section

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard
open scoped Topology

private theorem entrance_tail {P : ℝ[X]} (zero : P.eval 0=0) (focus : |P.derivative.eval 0|<2)
    (deg : 2<P.natDegree) (even : Even P.natDegree) (top : 0<P.leadingCoeff) (Δ : ℝ) :
    Tendsto (fun w => entranceDifference P Δ (-w)) atTop (𝓝 (-Δ)) := by
  have dr : (2:ℝ)<P.natDegree := by exact_mod_cast deg
  have family {σ : ℝ} (side : σ=1 ∨ σ= -1) : Nonempty (IncomingFamily (fun x => P.eval (σ*x)) 1) := by
    obtain ⟨_,tail⟩ := even_polynomial_tail rfl even top side
    exact incoming_family_of_focus zero (by simpa using focus) zero_lt_one
      (by rcases side with rfl|rfl <;> norm_num) (half_pos top) dr tail
  let A := (family (.inl rfl)).some
  let B := (family (.inr rfl)).some
  apply (translated_entrance_limit rfl deg even top Δ A B).congr
  intro w
  rw [entranceDifference,(B.solves _).incomingHit_eq zero_le_one,(A.solves _).incomingHit_eq zero_le_one]
  change -A.curve _ 0-(-B.curve _ 0)=_; ring

/-- The small translation preserves all old entrance changes and
appends a far incoming ray opposite to both its predecessor and the
direct sign of a gap-three exterior crest. -/
theorem InnerData.shifted_cap {m j q r d : ℕ} (U : InnerData m j q r d) (gm : 6 ≤ m) (gap : m=j+3)
    (even : Even m) (jo : Odd j) : MatchedCapBrackets m j q ((r+1)+1) := by
  let s := (-1:ℝ)^d
  have nz : s≠0 := pow_ne_zero _ (by norm_num)
  let diff := entranceDifference U.P
  let y := U.y
  have dg : 2<U.P.natDegree := by have := U.degree; omega
  have ev : Even U.P.natDegree := by rw [U.degree]; exact even
  have cont := incomingHit_continuous U.zero U.focus dg ev U.leading (.inr rfl)
  have keep (i : Fin (r+1)) : ∀ᶠ Δ in 𝓝 (0:ℝ), 0<diff 0 (y i)*diff Δ (y i) := by
    have stable : Continuous (fun Δ => diff 0 (y i)*diff Δ (y i)) :=
      continuous_const.mul ((cont.comp (continuous_const.sub continuous_id)).sub continuous_const)
    exact (stable.tendsto 0).eventually_const_lt (mul_self_pos.mpr (U.different i))
  let shift := fun z : ℝ => -s*z
  have limit : Tendsto shift (𝓝[>] 0) (𝓝 0) := by
    simpa only [shift,mul_zero,id_eq] using (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0)).const_mul (-s)
  obtain ⟨z,old,zp⟩ := ((limit.eventually (eventually_all.mpr keep)).and self_mem_nhdsWithin).exists
  let Δ := shift z
  have sign : 0<s*(-Δ) := by
    change 0<s*(-(-s*z)); rw [neg_mul,neg_neg,← mul_assoc]; exact mul_pos (mul_self_pos.mpr nz) zp
  have atTail := ((entrance_tail U.zero U.focus dg ev U.leading Δ).const_mul s).eventually_const_lt sign
  let i := Fin.last r
  obtain ⟨w,fresh,deep⟩ := (atTail.and (eventually_gt_atTop (-(y i)))).exists
  have sep : -w<y i := by linarith only [deep]
  let v := Fin.snoc (α:=fun _ => ℝ) y (-w)
  have anti : StrictAnti v := by
    apply Fin.strictAnti_iff_succ_lt.mpr
    intro k
    refine Fin.lastCases (by simpa [v,i] using sep) (fun j => ?_) k
    simpa only [v,← Fin.castSucc_succ,Fin.snoc_castSucc] using U.order (Fin.castSucc_lt_succ (i:=j))
  have shiftedLast : 0< -s*diff Δ (y i) := by
    rcases mul_pos_iff.mp U.last with ⟨p,l⟩|⟨n,r'⟩
    · exact mul_pos p (pos_of_mul_pos_right (old i) l.le)
    · exact mul_pos_of_neg_of_neg n (neg_of_mul_pos_right (old i) r'.le)
  have ends := alternating_cross shiftedLast fresh (by nlinarith only [sq_pos_of_ne_zero nz] : -s*s<0)
  have oldFlip (k : Fin r) := alternating_cross (old k.castSucc) (old k.succ) (U.flip k)
  have ne (k : Fin ((r+1)+1)) : diff Δ (v k)≠0 := Fin.lastCases
    (by simpa only [v,Fin.snoc_last] using (mul_ne_zero_iff.mp fresh.ne').2)
    (fun l => by simpa only [v,Fin.snoc_castSucc] using (mul_ne_zero_iff.mp (old l).ne').2) k
  have flip (k : Fin (r+1)) : diff Δ (v k.castSucc)*diff Δ (v k.succ)<0 := by
    refine Fin.lastCases (by simpa [v,i] using ends) (fun j => ?_) k
    simpa only [v,← Fin.castSucc_succ,Fin.snoc_castSucc] using oldFlip j
  have tail : diff Δ (v (Fin.last (r+1)))*(U.P.coeff j*(2-(3:ℝ)))<0 := by
    have result := mul_pos fresh U.oddTop
    change 0<(s*diff Δ (-w))*(s*U.P.coeff j) at result
    rw [mul_mul_mul_comm] at result
    have sg := pos_of_mul_pos_right result (mul_self_nonneg s)
    simpa only [v,Fin.snoc_last,mul_one,show (2:ℝ)-3= -1 by norm_num,mul_neg_one,mul_neg,neg_lt_zero] using sg
  exact Cap.cap_transfer U.degree gm gap (.inr rfl) even jo U.leading (mul_ne_zero_iff.mp U.oddTop.ne').2 U.high
    U.zero U.focus U.windows Δ v anti (fun i => sub_ne_zero.mp (ne i)) flip (by simpa only [Nat.cast_ofNat,diff,entranceDifference] using tail)

end ClassicalLienard

