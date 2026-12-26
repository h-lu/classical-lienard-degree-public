module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.DescendingMark
public import SparseLienard.CoordinateChange

public section

/-! Positive spatial and ordinate dilation of an actual marked half-flight. -/
noncomputable section
namespace SparseLienard
open Set Polynomial
attribute [local irreducible] field turnPotential

theorem DescendingMark.rescale {P : ℝ[X]} {ε σ H z A V : ℝ}
    (S : DescendingMark P ε σ H z) (ep : 0<ε) (unit : σ*σ=1) (zero : P.eval 0=0)
    (ap : 0<A) (vp : 0<V) :
    ∃ M : DescendingMark (rescaled P A V) (ε*(V/A)^2) σ (V*H) (A*z),
      M.upper=V*S.upper ∧ M.reference=V*S.reference ∧ M.lower=V*S.lower ∧
      M.time=S.time/(V/A) ∧ M.flight.path M.time 1=V*S.flight.path S.time 1 := by
  let F := S.flight.rescale ap vp
  let t := S.time/(V/A)
  have rate := div_pos vp ap
  have spot : (V/A)*t=S.time := mul_div_cancel₀ _ rate.ne'
  have inside : t∈Ioo 0 F.time := ⟨div_pos S.inside.1 rate,(div_lt_div_iff_of_pos_right rate).mpr S.inside.2⟩
  have x : F.path t 0=A*S.flight.path S.time 0 := by change A*S.flight.path ((V/A)*t) 0=_; rw [spot]
  have y : F.path t 1=V*S.flight.path S.time 1 := by change V*S.flight.path ((V/A)*t) 1=_; rw [spot]
  have radial : σ*F.path t 0=A*z := by rw [x,mul_left_comm,S.radial]
  have coord : σ*(A*z)=F.path t 0 := by rw [← radial,← mul_assoc,unit,one_mul]
  have turn : F.path t 1=(rescaled P A V).eval (σ*(A*z)) := by
    rw [y,S.turning,eval_rescaled,show σ*(A*z)/A=σ*z by field_simp]
  have ref : HalfFlight (field (rescaled P A V) (ε*(V/A)^2)) σ (V*S.reference) (-(V*H)) := by
    simpa only [mul_neg] using S.refFlight.rescale ap vp
  refine ⟨⟨V*S.upper,V*S.lower,V*S.reference,F,ref,t,inside,radial,turn,?_,
    mul_lt_mul_of_pos_left S.upper_lt vp,?_⟩,rfl,rfl,rfl,rfl,y⟩
  · simpa only [mul_neg] using mul_lt_mul_of_pos_left S.lower_lt vp
  · exact (F.turnRadius_eq (mul_pos ep (sq_pos_of_pos rate)) unit (by simp [zero]) inside
      (coord ▸ turn)).trans radial

end SparseLienard
