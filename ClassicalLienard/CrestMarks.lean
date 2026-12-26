module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.CrestFamily
public import SparseLienard.DescendingRescale

public section

noncomputable section
namespace ClassicalLienard.Cap
open Set Filter Polynomial SparseLienard
open scoped Topology

theorem crest_cuts {m : ℕ} (hm : 2 ≤ m) {c H : ℝ} (cp : 0<c) (hp : 0<H) :
    Nonempty (DescendingCuts (crest m c) H) := by
  obtain ⟨inc,fall,peak,roots⟩ := crest_geometry hm cp
  have pv : 0<2*c/((m:ℝ)+2) := by positivity
  obtain ⟨C,⟨past,val⟩,_⟩ := roots (-H-1) (by linarith only [hp,pv])
  have axis : crest m c 0=0 := by simp [crest,zero_pow (show m≠0 by omega)]
  apply descending_cuts_of_descent hp (by unfold crest; fun_prop) _ (peak ▸ pv) past
    (by linarith only [val]) (fall.antitoneOn.mono (fun _ hx => hx.1))
  intro x hx
  exact axis ▸ inc.monotoneOn (left_mem_Icc.mpr zero_le_one) hx hx.1

/-- Both sides and every bounded target are shot in the same finite
exterior field. The reference returns to the specified lower axis
height. The two turns have a radius-independent gap in potential. -/
theorem chart_marks {P : ℝ[X]} {m j : ℕ} (degree : P.natDegree=m) (two : 2 ≤ m) (jm : j < m)
    (even : Even m) (zero : P.eval 0=0) (focus : |P.derivative.eval 0|<2)
    (b M A : ℝ) {H : ℝ} (hp : 0<H) (D : DescendingCuts (crest m P.leadingCoeff) H) :
    ∀ᶠ R : ℝ in atTop, ∀ w∈Icc (-M) M ×ˢ Icc (-M) M, ∀ σ : ℝ, (σ=1 ∨ σ= -1) →
      ∀ h : ℝ, |h|≤A →
      let F := chart P m j b R⁻¹ w
      let ε := (R/R^m)^2
      ∃ z∈Ioo D.left D.right, ∃ S : DescendingMark F ε σ H z,
        S.flight.path S.time 1=h/R^m ∧ D.buffer<turnRadius F ε σ S.reference ∧
        turnRadius F ε σ S.reference≤D.cut ∧ D.gap<turnPotential F ε σ S.reference-turnPotential F ε σ S.upper := by
  obtain ⟨η,ep,shoot⟩ := focus_cuts_realize D hp
  have speed : Tendsto (fun R : ℝ => D.buffer/R^(m-1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))
  have level : Tendsto (fun R : ℝ => A/R^m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))
  filter_upwards [chart_uniform degree jm even b M D.cut ep,speed.eventually_lt_const ep,
    level.eventually_lt_const ep,eventually_gt_atTop (0:ℝ)] with R near slow small rp
  intro w hw σ side h hh
  have unit : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
  have f := chart_focus degree jm zero focus rp b w
  apply shoot f.1 f.2 (sq_pos_of_pos (div_pos rp (pow_pos rp m))) unit _ _ (near w hw σ side)
  · rw [abs_div,abs_of_pos (pow_pos rp m)]
    exact (div_le_div_of_nonneg_right hh (pow_pos rp m).le).trans_lt small
  · have powers : R^m=R^(m-1)*R := by rw [← pow_succ]; congr 1; omega
    rw [Real.sqrt_sq (div_pos rp (pow_pos rp m)).le,powers]
    convert slow using 1
    field_simp

/-- The two true flights of each mark are transported back to the
unscaled polynomial of the paper, including the physical turn ordinate. -/
theorem physical_marks {P : ℝ[X]} {m j : ℕ} (degree : P.natDegree=m) (two : 2 ≤ m) (jm : j < m)
    (even : Even m) (zero : P.eval 0=0) (focus : |P.derivative.eval 0|<2)
    (b M A : ℝ) {H : ℝ} (hp : 0<H) (D : DescendingCuts (crest m P.leadingCoeff) H) :
    ∀ᶠ R : ℝ in atTop, ∀ w∈Icc (-M) M ×ˢ Icc (-M) M, ∀ σ : ℝ, (σ=1 ∨ σ= -1) →
      ∀ h : ℝ, |h|≤A →
      let F := exterior P m j P.leadingCoeff b R w.1 w.2
      ∃ z∈Ioo D.left D.right, ∃ S : DescendingMark F 1 σ (R^m*H) (R*z), S.flight.path S.time 1=h := by
  filter_upwards [chart_marks degree two jm even zero focus b M A hp D,eventually_gt_atTop (0:ℝ)] with R marks rp
  intro w hw σ side h hh
  obtain ⟨z,hz,S,hit,_,_,_⟩ := marks w hw σ side h hh
  have unit : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
  have powp := pow_pos rp m
  have scaled := S.rescale (sq_pos_of_pos (div_pos rp powp)) unit (chart_focus degree jm zero focus rp b w).1 rp powp
  have eqF : rescaled (chart P m j b R⁻¹ w) R (R^m)=exterior P m j P.leadingCoeff b R w.1 w.2 := by
    apply Polynomial.funext
    intro x
    rw [eval_rescaled,chart_scale degree jm rp,show R*(x/R)=x by field_simp]
  have eqE : (R/R^m)^2*(R^m/R)^2=1 := by field_simp
  rw [eqF,eqE] at scaled
  obtain ⟨T,_,_,_,_,ord⟩ := scaled
  exact ⟨z,hz,T,ord.trans (by rw [hit]; field_simp)⟩

end ClassicalLienard.Cap
