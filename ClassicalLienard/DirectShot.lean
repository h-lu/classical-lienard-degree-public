module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.CapDomain

public section

noncomputable section
namespace ClassicalLienard.Cap
open Set Filter Polynomial SparseLienard
open scoped Topology
attribute [local irreducible] field turnPotential turnRadius lowerHit
set_option maxHeartbeats 800000

private theorem turn_in_band {P Q : ℝ[X]} {ε σ l a C d : ℝ} (nz : (-P).eval 0=0)
    (ep : 0<ε) (unit : σ*σ=1) (coord : ∀ x, Q.eval x=P.eval (σ*x))
    (G : RegularCrest Q l C) (ap : 0<a) (ac : a≤C)
    (early : ∀ x∈Icc 0 l, -(P.eval (σ*x))≤1/8) (wa : (1/2:ℝ)<(-P).eval (σ*a))
    (clock : Real.sqrt ε*C<1/8) (J : HalfFlight (field (-P) ε) σ (1/2) d) :
    let x := turnRadius (-P) ε σ (1/2)
    x∈Icc l C ∧ x≤a ∧ |P.eval (σ*x)+1/2|≤Real.sqrt ε*C := by
  obtain ⟨t,tm,tr,_⟩ := J.unique_turn nz ep
  let x := σ*J.path t 0
  have xp : 0<x := J.side t tm
  have xa : x≤a := by
    by_contra! far
    exact wa.not_ge (passed_value_le_upper_hit J ep.le unit ap ⟨t,⟨tm.1.le,tm.2.le⟩,far⟩)
  have xc := xa.trans ac
  obtain ⟨v,hv,ma,nn,loss⟩ := J.prefix_max_at_launch ep unit nz tm (sub_eq_zero.mp tr)
  simp only [eval_neg,sub_neg_eq_add] at ma nn loss
  change v∈Icc 0 x at hv
  have budget := mul_le_mul_of_nonneg_left xc (Real.sqrt_nonneg ε)
  have lv : l<v := by
    by_contra! before
    have lim := early v ⟨hv.1,before⟩
    linarith only [lim,loss,budget,clock]
  have lx := lv.le.trans hv.2
  have after := G.strictAntiOn.antitoneOn (show v∈Icc G.radius C from ⟨G.before.le.trans lv.le,hv.2.trans xc⟩)
    (show x∈Icc G.radius C from ⟨G.before.le.trans lx,xc⟩) hv.2
  rw [coord,coord] at after
  have top := ma x (right_mem_Icc.mpr xp.le)
  have same : P.eval (σ*x)=P.eval (σ*v) := le_antisymm after (by linarith only [top])
  dsimp only
  rw [J.turnRadius_eq ep unit nz tm (sub_eq_zero.mp tr)]
  refine ⟨⟨lx,xc⟩,xa,?_⟩
  change |P.eval (σ*x)+1/2|≤_
  rw [same,add_comm,abs_of_nonneg nn]; exact loss.trans budget

private theorem mirror_radius {P : ℝ[X]} {ε σ h k : ℝ} (ep : 0<ε) (z : P.eval 0=0)
    (F : HalfFlight (field P ε) σ h (-k)) : turnRadius (-P) ε σ k=turnRadius P ε σ h := by
  unfold turnRadius
  rw [show turnPotential (-P) ε σ k=turnPotential P ε σ h by simpa using F.reflected_turnPotential ep z]

private theorem make_direct {P : ℝ[X]} {ε σ l b a C K u v : ℝ}
    (z : P.eval 0=0) (ep : 0<ε) (unit : σ*σ=1)
    (lp : 0<l) (la : l<a) (ab : a<b) (long : ε≤(b^2-a^2)/2)
    (I : HalfFlight (field P ε) σ v (-(1/2))) (A : HalfFlight (field P ε) σ u (-1))
    (past : K≤turnRadius P ε σ u) (stop : turnRadius P ε σ u≤C) (ur : b<turnRadius P ε σ u)
    (x : ℝ) (loc : x∈Icc l C) (xa : x≤a) (exactRadius : turnRadius P ε σ v=x)
    (err : |P.eval (σ*x)+1/2|≤Real.sqrt ε*C) (upper : v<u) :
    ∃ x∈Icc l C, ∃ S : DescendingMark P ε σ 1 x, S.lower= -(1/2) ∧ S.reference=u ∧
      |S.flight.path S.time 1+(1/2)|≤Real.sqrt ε*C ∧
      K≤turnRadius P ε σ S.reference ∧ turnRadius P ε σ S.reference≤C ∧
      ε≤turnPotential P ε σ S.reference-turnPotential P ε σ S.upper := by
  obtain ⟨s,sm,st,_⟩ := I.unique_turn z ep
  have hit := (I.turnRadius_eq ep unit z sm (sub_eq_zero.mp st)).symm.trans exactRadius
  have atTurn : I.path s 1=P.eval (σ*x) := by
    rw [← hit,← mul_assoc,unit,one_mul]; exact sub_eq_zero.mp st
  let S : DescendingMark P ε σ 1 x := ⟨v,-(1/2),u,I,A,s,sm,hit,atTurn,by norm_num,upper,exactRadius⟩
  refine ⟨x,loc,S,rfl,rfl,?_,past,stop,?_⟩
  · change |I.path s 1+1/2|≤_; rwa [atTurn]
  · have si := I.turnRadius_sq ep z
    rw [exactRadius] at si
    have ref := A.turnRadius_sq ep z
    have lo := (sq_le_sq₀ (lp.le.trans loc.1) (lp.trans la).le).mpr xa
    have bp := (lp.trans la).trans ab
    have hi := (sq_le_sq₀ bp.le (bp.trans ur).le).mpr ur.le
    change ε≤turnPotential P ε σ u-turnPotential P ε σ v
    linarith only [long,si,ref,lo,hi]

/-- An exact reflected launch from -1/2 and the closed reference
from -1. Their turns are separated in potential and the ordinate
at the earlier turn differs from -1/2 by at most the flight loss. -/
private theorem reflected_direct {P Q : ℝ[X]} {ε σ l b a C K : ℝ}
    (z : P.eval 0=0) (focus : |P.derivative.eval 0|<2*Real.sqrt ε) (ep : 0<ε) (unit : σ*σ=1)
    (coord : ∀ x, Q.eval x=P.eval (σ*x)) (G : RegularCrest Q l C)
    (lp : 0<l) (la : l<a) (ab : a<b) (bc : b<C)
    (early : ∀ x∈Icc 0 l, -(P.eval (σ*x))≤1/8) (wall : P.eval (σ*a)< -(1/2))
    (prefixB : ∀ x∈Icc 0 b, -(P.eval (σ*x))≤7/8) (outer : P.eval (σ*C)< -1)
    (clock : Real.sqrt ε*C<1/8) (long : ε≤(b^2-a^2)/2)
    {u : ℝ} (A : HalfFlight (field P ε) σ u (-1))
    (past : K≤turnRadius P ε σ u) (stop : turnRadius P ε σ u≤C) :
    ∃ x∈Icc l C, ∃ S : DescendingMark P ε σ 1 x, S.lower= -(1/2) ∧ S.reference=u ∧
      |S.flight.path S.time 1+(1/2)|≤Real.sqrt ε*C ∧
      K≤turnRadius P ε σ S.reference ∧ turnRadius P ε σ S.reference≤C ∧
      ε≤turnPotential P ε σ S.reference-turnPotential P ε σ S.upper := by
  have ap := lp.trans la
  have bp := ap.trans ab
  have nz : (-P).eval 0=0 := by simp [z]
  have nf : |(-P).derivative.eval 0|<2*Real.sqrt ε := by simpa using focus
  have wa : (1/2:ℝ)<(-P).eval (σ*a) := by rw [eval_neg]; linarith only [wall]
  obtain ⟨d,⟨J⟩⟩ := halfFlight_of_focus_barrier nz nf ep unit (by norm_num : (0:ℝ)<1/2) ap wa
  obtain ⟨I',_⟩ := J.exists_flip
  have I : HalfFlight (field P ε) σ (-d) (-(1/2)) := by simpa only [neg_neg] using I'
  obtain ⟨B',_⟩ := A.exists_flip
  have B : HalfFlight (field (-P) ε) σ 1 (-u) := by simpa only [neg_neg] using B'
  have ur : b<turnRadius P ε σ u := by
    rw [← mirror_radius ep z A,turnRadius]
    exact (B.turn_radius_bounds ep unit nz (bp.trans bc) (by rw [eval_neg]; linarith only [outer])
      (fun x hx => by simpa only [eval_neg] using prefixB x hx)
      (by linarith only [clock,mul_le_mul_of_nonneg_left bc.le (Real.sqrt_nonneg ε)])).1
  let x := turnRadius (-P) ε σ (1/2)
  obtain ⟨loc,xa,err⟩ := turn_in_band nz ep unit coord G ap (ab.trans bc).le early wa clock J
  apply make_direct z ep unit lp la ab long I A past stop ur x loc xa (mirror_radius ep z I).symm err
  simpa only [neg_neg] using neg_lt_neg (strict_hit_of_launch ep unit J B (by norm_num : (1/2:ℝ)<1))

end ClassicalLienard.Cap
