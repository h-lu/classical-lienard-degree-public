module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.AscendingMark

public section

/-! A uniform ordinate error on a compact rising branch gives a prescribed
physical turn with a common-launch turn on the opposite side. The radial and
ordinate scales are independent. -/
noncomputable section
namespace SparseLienard
open Set Polynomial

theorem ascending_mark_of_scaled_error {P : ℝ[X]} {E : ℝ → ℝ} {R V l a r δ : ℝ}
    (dvd : X^2∣P) (rp : 0<R) (vp : 0<V) (lp : 0<l) (la : l<a) (ar : a<r)
    (rise : MonotoneOn E (Icc 0 r)) (pos : δ<E a) (first : 3*δ<E a-E l)
    (second : 3*δ<E r-E a) (clock : R*r<V*δ)
    (approximation : ∀ σ : ℝ, σ=1 ∨ σ= -1 → ∀ t∈Icc 0 r, |P.eval (σ*(R*t))/V-E t|<δ) :
    ∃ A : AscendingMark P 1 (R*a) (R*l) (R*r),
      V*(E a-δ)<A.height ∧ A.height<V*(E a+2*δ) := by
  have ap := lp.trans la
  have rpos := ap.trans ar
  have bounds (σ : ℝ) (side : σ=1 ∨ σ= -1) (t : ℝ) (loc : t∈Icc 0 r) :
      V*(E t-δ)<P.eval (σ*(R*t)) ∧ P.eval (σ*(R*t))<V*(E t+δ) := by
    obtain ⟨low,high⟩ := abs_lt.mp (approximation σ side t loc)
    have left := (lt_div_iff₀ vp).mp (show E t-δ<P.eval (σ*(R*t))/V by linarith)
    have right := (div_lt_iff₀ vp).mp (show P.eval (σ*(R*t))/V<E t+δ by linarith)
    exact ⟨by simpa only [mul_comm V] using left,by simpa only [mul_comm V] using right⟩
  have majorant (σ : ℝ) (side : σ=1 ∨ σ= -1) (u : ℝ) (loc : u∈Icc 0 r) :
      ∀ x∈Icc 0 (R*u), P.eval (σ*x)≤V*(E u+δ) := by
    intro x hx
    have xu : x/R≤u := (div_le_iff₀ rp).mpr (by simpa only [mul_comm u R] using hx.2)
    have xn : 0≤x/R := div_nonneg hx.1 rp.le
    have p := (bounds σ side (x/R) ⟨xn,xu.trans loc.2⟩).2
    rw [show R*(x/R)=x by field_simp] at p
    exact p.le.trans (mul_le_mul_of_nonneg_left (add_le_add_left (rise ⟨xn,xu.trans loc.2⟩ loc xu) _) vp.le)
  have lo := (bounds 1 (.inl rfl) a ⟨ap.le,ar.le⟩).1
  have br := (bounds 1 (.inl rfl) r ⟨rpos.le,le_rfl⟩).1
  have bl := (bounds (-1) (.inr rfl) r ⟨rpos.le,le_rfl⟩).1
  rw [one_mul] at lo br
  rw [neg_one_mul] at bl
  have timeA := (mul_lt_mul_of_pos_left ar rp).trans clock
  have timeL := (mul_lt_mul_of_pos_left la rp).trans timeA
  have room := mul_pos vp (show 0<E a-E l-3*δ by linarith)
  have space := mul_pos vp (show 0<E r-E a-3*δ by linarith)
  obtain ⟨A,upper⟩ := ascending_mark dvd zero_lt_one (mul_pos rp ap) (mul_pos rp rpos) (mul_pos rp rpos)
    ((mul_pos vp (sub_pos.mpr pos)).trans lo)
    (by simpa only [one_mul] using majorant 1 (.inl rfl) a ⟨ap.le,ar.le⟩)
    (by rw [Real.sqrt_one,one_mul]; linarith only [timeA,br,space])
    (by simpa only [neg_one_mul] using majorant (-1) (.inr rfl) l ⟨lp.le,(la.trans ar).le⟩)
    (by rw [Real.sqrt_one,one_mul]; linarith only [timeL,lo,room])
    (by rw [Real.sqrt_one,one_mul]; linarith only [timeA,bl,space])
  rw [Real.sqrt_one,one_mul] at upper
  exact ⟨A,lo.trans_le A.lower_launch,by linarith only [upper,timeA]⟩

end SparseLienard

