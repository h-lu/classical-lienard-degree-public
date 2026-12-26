module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.SelectedLevels
public import ClassicalLienard.CapLowerHit

public section

noncomputable section
namespace ClassicalLienard.Cap
open Set Filter Polynomial SparseLienard
open scoped Topology
attribute [local irreducible] field lowerHit turnPotential chart radialChart levelLaunch
set_option maxHeartbeats 700000

theorem selected_physical_mark {P : ℝ[X]} {m j : ℕ} (degree : P.natDegree=m) (gm : 2 < m) (jm : j < m)
    (even : Even m) (cp : 0<P.leadingCoeff) (zero : P.eval 0=0) (focus : |P.derivative.eval 0|<2)
    (b M A σ : ℝ) (side : σ=1 ∨ σ= -1) {H : ℝ} (hp : 0<H) (D : DescendingCuts (crest m P.leadingCoeff) H) :
    ∀ᶠ R : ℝ in atTop, ∀ w∈Icc (-M) M ×ˢ Icc (-M) M, ∀ y, |y|≤A →
      let W := exterior P m j P.leadingCoeff b R w.1 w.2
      ∃ z∈Ioo D.left D.right, ∃ S : DescendingMark W 1 σ (R^m*H) (R*z),
        S.flight.path S.time 1=y ∧ S.upper=R^m*levelLaunch P m j b σ R D.left D.right w y ∧
        S.reference=R^m*referenceHeight P m j b R H σ w := by
  filter_upwards [level_selection degree (by omega) jm even cp zero focus b M A σ side hp D,
    eventually_gt_atTop (0:ℝ)] with R selected rp w hw y hy
  obtain ⟨x,hx,S,hit,up,ref,_,_⟩ := (selected.2 w hw).2.2 y hy
  let F := chart P m j b R⁻¹ w
  let ε := (R/R^m)^2
  have pos := pow_pos rp m
  have unit : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
  have scaled := S.rescale (sq_pos_of_pos (div_pos rp pos)) unit (chart_focus degree jm zero focus rp b w).1 rp pos
  have literal : rescaled F R (R^m)=exterior P m j P.leadingCoeff b R w.1 w.2 := by
    apply Polynomial.funext; intro x
    rw [eval_rescaled,chart_scale degree jm rp,show R*(x/R)=x by field_simp]
  rw [literal,show ε*(R^m/R)^2=1 by dsimp [ε]; field_simp] at scaled
  obtain ⟨T,upper,reference,_,_,height⟩ := scaled
  exact ⟨x,hx,T,height.trans (by rw [hit]; field_simp),upper.trans (congrArg _ up),reference.trans (congrArg _ ref)⟩

/-- The lower-hit limit holds along the canonical upper section, with
simultaneously varying controls, exterior radii and prescribed ordinates. -/
theorem canonical_hit_limit {ι : Type*} {f : Filter ι} {P : ℝ[X]} {m j : ℕ}
    (degree : P.natDegree=m) (gm : 2 < m) (jm : j < m) (even : Even m) (cp : 0<P.leadingCoeff)
    (zero : P.eval 0=0) (focus : |P.derivative.eval 0|<2) (b M σ : ℝ) (side : σ=1 ∨ σ= -1)
    {H : ℝ} (hp : 0<H) (D : DescendingCuts (crest m P.leadingCoeff) H)
    {w : ι → ℝ×ℝ} {R y : ι → ℝ} {a : ℝ} (large : Tendsto R f atTop)
    (boxed : ∀ᶠ i in f, w i∈Icc (-M) M ×ˢ Icc (-M) M) (target : Tendsto y f (𝓝 a)) :
    Tendsto (fun i => lowerHit (field (exterior P m j P.leadingCoeff b (R i) (w i).1 (w i).2) 1) σ
      ((R i)^m*levelLaunch P m j b σ (R i) D.left D.right (w i) (y i))) f (𝓝 (incomingHit P 1 σ a)) := by
  let W := fun i => exterior P m j P.leadingCoeff b (R i) (w i).1 (w i).2
  let h := fun i => (R i)^m*levelLaunch P m j b σ (R i) D.left D.right (w i) (y i)
  let K := {i | ∃ z∈Ioo D.left D.right, ∃ S : DescendingMark (W i) 1 σ ((R i)^m*H) ((R i)*z),
    S.flight.path S.time 1=y i ∧ S.upper=h i}
  have ready : K∈f := by
    filter_upwards [large.eventually (selected_physical_mark degree gm jm even cp zero focus b M (|a|+1) σ side hp D),
      boxed,target.abs.eventually_lt_const (lt_add_one _)] with i shoots hw cap
    obtain ⟨x,hx,S,hit,up,_⟩ := shoots (w i) hw (y i) cap.le
    exact ⟨x,hx,S,hit,up⟩
  let sub := fun i : K => i.val
  have full : range sub∈f := by simpa only [sub,Subtype.range_coe] using ready
  apply (tendsto_comap'_iff (i:=sub) full).mp
  have incl : Tendsto sub (comap sub f) f := tendsto_comap
  choose z loc S hit up using fun i : K => i.property
  have ht : Tendsto (fun i : K => (S i).flight.path (S i).time 1) (comap sub f) (𝓝 a) :=
    (target.comp incl).congr (fun i => (hit i).symm)
  have limit := lower_hit_limit zero degree cp even gm jm focus b M σ side D S (large.comp incl)
    (incl.eventually boxed) (.of_forall loc) ht
  exact limit.congr (fun i => by
    change (S i).lower=lowerHit (field (W i.val) 1) σ (h i.val)
    rw [← up i,lowerHit_eq (S i).flight])

end ClassicalLienard.Cap

