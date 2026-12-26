module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.CrestDescentGap
public import SparseLienard.VaryingOrdinary

@[expose] public section

/-! A prescribed ascending turn and the physical opposite half-flight
at the same upper launch, using barriers solely on finite intervals. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology
set_option maxHeartbeats 500000
attribute [local irreducible] field lowerHit turnPotential

/-- The launch, both canonical first hits, and the two genuine turn
times. The right turn is prescribed and the left turn is localized. -/
structure AscendingMark (P : ℝ[X]) (ε a l r : ℝ) where
  height : ℝ
  right : HalfFlight (field P ε) 1 height (lowerHit (field P ε) 1 height)
  left : HalfFlight (field P ε) (-1) height (lowerHit (field P ε) (-1) height)
  rightTime : ℝ
  leftTime : ℝ
  right_inside : rightTime∈Ioo 0 right.time
  left_inside : leftTime∈Ioo 0 left.time
  right_turn : right.path rightTime 1=P.eval (right.path rightTime 0)
  left_turn : left.path leftTime 1=P.eval (left.path leftTime 0)
  prescribed : right.path rightTime 0=a
  partner : l< -left.path leftTime 0 ∧ -left.path leftTime 0≤r
  lower_launch : P.eval a≤height

private theorem canonical_shot {P : ℝ[X]} {ε σ h R : ℝ} (dvd : X^2∣P) (ep : 0<ε) (unit : σ*σ=1)
    (hp : 0<h) (rp : 0<R) (barrier : h<P.eval (σ*R)) :
    Nonempty (HalfFlight (field P ε) σ h (lowerHit (field P ε) σ h)) := by
  obtain ⟨_,⟨H⟩⟩ := halfFlight_of_radius_barrier dvd ep unit hp rp barrier
  rw [lowerHit_eq H]; exact ⟨H⟩

/-- A finite barrier beyond the requested radius and a strict buffer on
the opposite profile construct the ascending mark and its partner. -/
theorem ascending_mark {P : ℝ[X]} {ε a R l r M K : ℝ} (dvd : X^2∣P) (ep : 0<ε)
    (ap : 0<a) (rp : 0<R) (rr : 0<r) (value : 0<P.eval a)
    (before : ∀ x∈Icc 0 a, P.eval x≤M) (barrier : M+Real.sqrt ε*a<P.eval R)
    (leftBefore : ∀ x∈Icc 0 l, P.eval (-x)≤K) (leftRoom : K+Real.sqrt ε*l<P.eval a)
    (leftBarrier : M+Real.sqrt ε*a<P.eval (-r)) :
    ∃ A : AscendingMark P ε a l r, A.height≤M+Real.sqrt ε*a := by
  let low := P.eval a/2
  let high := (M+Real.sqrt ε*a+P.eval R)/2
  have zero := ((double_zero_iff P).mp dvd).1
  have start : 0<low := half_pos value
  have lowValue : low<P.eval a := half_lt_self value
  have ma := before a (right_mem_Icc.mpr ap.le)
  have upper : M+Real.sqrt ε*a<high := by dsimp [high]; linarith only [barrier]
  have stop : high<P.eval R := by dsimp [high]; linarith only [barrier]
  have lh : low<high := by linarith only [lowValue,ma,upper,mul_nonneg (Real.sqrt_nonneg ε) ap.le]
  let T := turnPotential P ε 1
  have family {y : ℝ} (hy : y∈Icc low high) := canonical_shot dvd ep (by norm_num : (1:ℝ)*1=1) (start.trans_le hy.1) rp
    (by simpa only [one_mul] using hy.2.trans_lt stop)
  have cont : ContinuousOn T (Icc low high) := by
    intro y hy
    let H := (family hy).some
    obtain ⟨t,ti,tr,_⟩ := H.unique_turn zero ep
    exact (H.turn_germ ep one_ne_zero zero ti (sub_eq_zero.mp tr)).1.continuousAt.continuousWithinAt
  let F := (family (left_mem_Icc.mpr lh.le)).some
  let G := (family (right_mem_Icc.mpr lh.le)).some
  obtain ⟨t,ti,tr,_⟩ := F.unique_turn zero ep
  have first : F.path t 0<a := by
    by_contra! far
    obtain ⟨x,_,maximal,loss,_⟩ := F.prefix_max_at_launch ep (by norm_num) zero ti (sub_eq_zero.mp tr)
    simp only [one_mul] at maximal loss
    have passed := maximal a ⟨ap.le,far⟩
    linarith only [lowValue,passed,loss]
  have t0 : T low<a^2/2 := by
    dsimp only [T]; rw [F.turnPotential_eq ep zero ti (sub_eq_zero.mp tr)]
    have pos : 0<F.path t 0 := by simpa only [one_mul] using F.side t ti
    exact div_lt_div_of_pos_right (pow_lt_pow_left₀ first pos.le (by decide : (2:ℕ)≠0)) (by norm_num)
  have beyond := G.turn_radius_bounds ep (by norm_num) zero rp (by simpa using stop)
    (fun x hx => by simpa using before x hx) upper
  have t1 : a^2/2<T high := by
    have le : 0≤T high := by
      obtain ⟨s,hs,atTurn,_⟩ := G.unique_turn zero ep
      dsimp only [T]; rw [G.turnPotential_eq ep zero hs (sub_eq_zero.mp atTurn)]; positivity
    have cmp := pow_lt_pow_left₀ beyond.1 ap.le (by decide : (2:ℕ)≠0)
    change a^2<(Real.sqrt (2*T high))^2 at cmp
    rw [Real.sq_sqrt (by positivity)] at cmp; linarith only [cmp]
  obtain ⟨y,inside,hit⟩ := intermediate_value_Ioo lh.le cont (show a^2/2∈Ioo (T low) (T high) from ⟨t0,t1⟩)
  let H := (family ⟨inside.1.le,inside.2.le⟩).some
  obtain ⟨s,hs,st,_⟩ := H.unique_turn zero ep
  have st' := sub_eq_zero.mp st
  have pos : 0<H.path s 0 := by simpa only [one_mul] using H.side s hs
  have sqr := (H.turnPotential_eq ep zero hs st').symm.trans hit
  have atA : H.path s 0=a := (sq_eq_sq₀ pos.le ap.le).mp (by linarith only [sqr])
  obtain ⟨x,hx,maximal,loss,cost⟩ := H.prefix_max_at_launch ep (by norm_num) zero hs st'
  simp only [one_mul,atA] at hx maximal loss cost
  have byValue : P.eval a≤y := by linarith only [maximal a (right_mem_Icc.mpr ap.le),loss]
  have byM : y≤M+Real.sqrt ε*a := by linarith only [cost,before x hx]
  let J := (canonical_shot dvd ep (by norm_num : (-1:ℝ)*(-1)=1) (value.trans_le byValue) rr
    (by simpa only [neg_one_mul] using byM.trans_lt leftBarrier)).some
  have loc := J.turn_radius_bounds ep (by norm_num) zero rr (by simpa only [neg_one_mul] using byM.trans_lt leftBarrier)
    (fun x hx => by simpa only [neg_one_mul] using leftBefore x hx) (leftRoom.trans_le byValue)
  obtain ⟨u,ut,uv,_⟩ := J.unique_turn zero ep
  have jp : 0< -J.path u 0 := by simpa only [neg_one_mul] using J.side u ut
  rw [J.turnPotential_eq ep zero ut (sub_eq_zero.mp uv),show 2*((J.path u 0)^2/2)=(J.path u 0)^2 by ring,
    ← neg_sq (J.path u 0),Real.sqrt_sq jp.le] at loc
  exact ⟨⟨y,H,J,s,u,hs,ut,st',sub_eq_zero.mp uv,atA,loc,byValue⟩,byM⟩

/-- When the marked height escapes, the physical common-launch
displacement tends to the ordinary-limit difference of the limiting
primitive. The one-sided tail bounds extend only to the localized
turns of the two actual half-flights. -/
theorem ascending_mark_gap_limit {ι : Type*} {f : Filter ι} {P : ℝ[X]} {F : ι → ℝ[X]}
    {ε c d K : ℝ} {a l r : ι → ℝ} (A : ∀ i, AscendingMark (F i) ε (a i) (l i) (r i))
    (dvd : X^2∣P) (ep : 0<ε) (cp : 0<c) (deg : 2<d) (z : ∀ i, (F i).eval 0=0)
    (tail : ∀ σ∈({(1:ℝ),-1}:Set ℝ), ∀ x≥K, c*x^d≤P.eval (σ*x))
    (rightTail : ∀ᶠ i in f, ∀ x∈Icc K (a i), c*x^d≤(F i).eval x)
    (leftTail : ∀ᶠ i in f, ∀ x∈Icc K (r i), c*x^d≤(F i).eval (-x))
    (grow : Tendsto (fun i => (F i).eval (a i)) f atTop)
    (conv : ∀ σ∈({(1:ℝ),-1}:Set ℝ), ∀ R≥(0:ℝ),
      TendstoUniformlyOn (fun i x => (F i).eval (σ*x)) (fun x => P.eval (σ*x)) f (Icc 0 R)) :
    Tendsto (fun i => lowerHit (field (F i) ε) 1 (A i).height-lowerHit (field (F i) ε) (-1) (A i).height)
      f (𝓝 (ordinaryLimit P ε 1-ordinaryLimit P ε (-1))) := by
  have launch := tendsto_atTop_mono (fun i => (A i).lower_launch) grow
  have right := ordinary_hits_tendsto_of_turn_tails (fun i => (A i).right) dvd ep (by norm_num) cp deg z
    (fun i => (A i).right_inside) (fun i => (A i).right_turn) (tail 1 (by simp))
    (by simpa only [one_mul,AscendingMark.prescribed] using rightTail) launch (conv 1 (by simp))
  have left := ordinary_hits_tendsto_of_turn_tails (fun i => (A i).left) dvd ep (by norm_num) cp deg z
    (fun i => (A i).left_inside) (fun i => (A i).left_turn) (tail (-1) (by simp))
    (by filter_upwards [leftTail] with i hi; intro x hx; simp only [neg_one_mul] at hx ⊢
        exact hi x ⟨hx.1,hx.2.trans (A i).partner.2⟩) launch (conv (-1) (by simp))
  exact right.sub left

end SparseLienard
