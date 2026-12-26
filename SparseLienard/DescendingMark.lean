module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.CrestDescentGap

@[expose] public section

/-! Shooting to a prescribed descending turn from a common negative reference.
The construction uses two finite barriers and continuity of the physical turning
radius. All ordinates and times here are those of actual half-flights. -/
noncomputable section
namespace SparseLienard
open Set Polynomial
set_option maxHeartbeats 600000
attribute [local irreducible] field lowerHit turnPotential

def turnRadius (P : ℝ[X]) (ε σ h : ℝ) := Real.sqrt (2*turnPotential P ε σ h)

theorem HalfFlight.turnRadius_eq {P : ℝ[X]} {ε σ h b t : ℝ}
    (F : HalfFlight (field P ε) σ h b) (ep : 0<ε) (unit : σ*σ=1) (zero : P.eval 0=0)
    (inside : t∈Ioo 0 F.time) (atTurn : F.path t 1=P.eval (F.path t 0)) :
    turnRadius P ε σ h=σ*F.path t 0 := by
  have sqr : (σ*F.path t 0)^2=(F.path t 0)^2 := by rw [mul_pow,sq σ,unit,one_mul]
  rw [turnRadius,F.turnPotential_eq ep zero inside atTurn,show 2*((F.path t 0)^2/2)=(F.path t 0)^2 by ring,
    ← sqr,Real.sqrt_sq (F.side t inside).le]

theorem HalfFlight.turnRadius_sq {P : ℝ[X]} {ε σ h b : ℝ}
    (F : HalfFlight (field P ε) σ h b) (ep : 0<ε) (zero : P.eval 0=0) :
    (turnRadius P ε σ h)^2=2*turnPotential P ε σ h := by
  obtain ⟨t,ht,tr,_⟩ := F.unique_turn zero ep
  unfold turnRadius
  apply Real.sq_sqrt
  rw [F.turnPotential_eq ep zero ht (sub_eq_zero.mp tr)]
  positivity

/-- An exact turn, its time on the trajectory, and a later reference
with a common prescribed lower ordinate. -/
structure DescendingMark (P : ℝ[X]) (ε σ H z : ℝ) where
  upper : ℝ
  lower : ℝ
  reference : ℝ
  flight : HalfFlight (field P ε) σ upper lower
  refFlight : HalfFlight (field P ε) σ reference (-H)
  time : ℝ
  inside : time∈Ioo 0 flight.time
  radial : σ*flight.path time 0=z
  turning : flight.path time 1=P.eval (σ*z)
  lower_lt : -H<lower
  upper_lt : upper<reference
  radius : turnRadius P ε σ upper=z

theorem DescendingMark.reference_eq {P : ℝ[X]} {ε σ H z : ℝ} (A : DescendingMark P ε σ H z) :
    A.reference= -lowerHit (field (-P) ε) σ H := by
  obtain ⟨G,_⟩ := A.refFlight.exists_flip
  have eq := lowerHit_eq G
  simpa only [neg_neg] using congrArg Neg.neg eq |>.symm

/-- A positive inner barrier supplies a short reflected shot. The outer
barrier supplies the whole shooting interval. The launch buffer forces
the final reflected shot past B. Thus every intermediate radius z is
realized, including radii where the primitive vanishes. -/
theorem descending_mark {P : ℝ[X]} {ε σ H p z B C K : ℝ}
    (dvd : X^2∣P) (ep : 0<ε) (unit : σ*σ=1)
    (pp : 0<p) (pz : p<z) (zB : z<B) (BC : B<C)
    (inner : 0<P.eval (σ*p)) (outer : P.eval (σ*C)< -H)
    (early : ∀ x∈Icc 0 B, -P.eval (σ*x)≤K) (room : K+Real.sqrt ε*B<H) :
    ∃ A : DescendingMark P ε σ H z,
      B<turnRadius P ε σ A.reference ∧ turnRadius P ε σ A.reference≤C := by
  have zero := ((double_zero_iff P).mp dvd).1
  have nz : (-P).eval 0=0 := by simp [zero]
  have pB := pz.trans zB
  have cp := (pp.trans pB).trans BC
  have dneg : X^2∣-P := dvd_neg.mpr dvd
  have stop : H<(-P).eval (σ*C) := by simpa only [eval_neg,neg_neg] using neg_lt_neg outer
  let a := P.eval (σ*p)/2
  have ap : 0<a := half_pos inner
  have small : a<P.eval (σ*p) := half_lt_self inner
  obtain ⟨b,⟨F⟩⟩ := halfFlight_of_radius_barrier dvd ep unit ap pp small
  obtain ⟨G,_⟩ := F.exists_flip
  let T := turnRadius (-P) ε σ
  have transfer : T (-b)=turnRadius P ε σ a := by
    unfold T turnRadius; rw [F.reflected_turnPotential ep zero]
  obtain ⟨t,ht,tr,_⟩ := F.unique_turn zero ep
  have short : T (-b)≤p := by
    rw [transfer,F.turnRadius_eq ep unit zero ht (sub_eq_zero.mp tr)]
    by_contra! far
    exact small.not_ge (passed_value_le_upper_hit F ep.le unit pp ⟨t,⟨ht.1.le,ht.2.le⟩,far⟩)
  obtain ⟨s,hs,sv,_⟩ := G.unique_turn nz ep
  have rad := G.turnRadius_eq ep unit nz hs (sub_eq_zero.mp sv)
  have before : σ*G.path s 0≤B := rad ▸ short.trans pB.le
  obtain ⟨x,hx,_,_,cost⟩ := G.prefix_max_at_launch ep unit nz hs (sub_eq_zero.mp sv)
  have cap := early x ⟨hx.1,hx.2.trans before⟩
  simp only [eval_neg] at cost
  have order : -b<H := by
    linarith only [room,cost,cap,mul_le_mul_of_nonneg_left before (Real.sqrt_nonneg ε)]
  have family {y : ℝ} (hy : y∈Icc (-b) H) :
      Nonempty (HalfFlight (field (-P) ε) σ y (lowerHit (field (-P) ε) σ y)) := by
    obtain ⟨_,⟨J⟩⟩ := halfFlight_of_radius_barrier dneg ep unit ((neg_pos.mpr F.lower_neg).trans_le hy.1)
      cp (hy.2.trans_lt stop)
    rw [lowerHit_eq J]; exact ⟨J⟩
  let U := (family (right_mem_Icc.mpr order.le)).some
  have bounds := U.turn_radius_bounds ep unit nz cp stop (by simpa only [eval_neg] using early) room
  have cont : ContinuousOn T (Icc (-b) H) := by
    intro y hy
    let J := (family hy).some
    obtain ⟨v,hv,turn,_⟩ := J.unique_turn nz ep
    have sn : σ≠0 := by rintro rfl; norm_num at unit
    exact Real.continuous_sqrt.continuousAt.comp
      (continuousAt_const.mul (J.turn_germ ep sn nz hv (sub_eq_zero.mp turn)).1.continuousAt) |>.continuousWithinAt
  obtain ⟨y,hy,hit⟩ := intermediate_value_Ioo order.le cont
    (show z∈Ioo (T (-b)) (T H) from ⟨short.trans_lt pz,zB.trans bounds.1⟩)
  let J := (family ⟨hy.1.le,hy.2.le⟩).some
  have flip {v w : ℝ} (I : HalfFlight (field (-P) ε) σ v w) :
      Nonempty (HalfFlight (field P ε) σ (-w) (-v)) := by
    obtain ⟨V,_⟩ := I.exists_flip
    exact ⟨by simpa only [neg_neg] using V⟩
  let V := (flip J).some
  let W := (flip U).some
  have mirror {v w : ℝ} (I : HalfFlight (field P ε) σ v (-w)) : T w=turnRadius P ε σ v := by
    unfold T turnRadius
    rw [show turnPotential (-P) ε σ w=turnPotential P ε σ v by simpa using I.reflected_turnPotential ep zero]
  have mark := (mirror V).symm.trans hit
  have high := mirror W
  change B<T H ∧ T H≤C at bounds
  rw [high] at bounds
  obtain ⟨q,hq,turn,_⟩ := V.unique_turn zero ep
  have coord := (V.turnRadius_eq ep unit zero hq (sub_eq_zero.mp turn)).symm.trans mark
  have coord' : σ*z=V.path q 0 := by rw [← coord,← mul_assoc,unit,one_mul]
  refine ⟨⟨_,_,_,V,W,q,hq,coord,?_,neg_lt_neg hy.2,?_,mark⟩,bounds⟩
  · rw [coord']; exact sub_eq_zero.mp turn
  · exact neg_lt_neg (J.lower_lt_of_launch U ep unit dneg hy.2)

/-- A common upper bound for the moving radii gives a quantitative
gap in the physical turning potential, uniform over all such marks. -/
theorem DescendingMark.potential_gap {P : ℝ[X]} {ε σ H z b B : ℝ}
    (A : DescendingMark P ε σ H z) (ep : 0<ε) (zero : P.eval 0=0)
    (zp : 0≤z) (zb : z≤b) (bB : b<B) (later : B<turnRadius P ε σ A.reference) :
    0<(B^2-b^2)/2 ∧ (B^2-b^2)/2<turnPotential P ε σ A.reference-turnPotential P ε σ A.upper := by
  have low := A.flight.turnRadius_sq ep zero
  rw [A.radius] at low
  have hi := A.refFlight.turnRadius_sq ep zero
  have gap := pow_lt_pow_left₀ later ((zp.trans zb).trans bB.le) (by decide : (2:ℕ)≠0)
  have pos := pow_lt_pow_left₀ bB (zp.trans zb) (by decide : (2:ℕ)≠0)
  have sm := pow_le_pow_left₀ zp zb 2
  constructor <;> linarith only [low,hi,gap,pos,sm]

end SparseLienard
