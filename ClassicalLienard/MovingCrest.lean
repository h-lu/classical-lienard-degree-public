module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.CrestMarks
public import SparseLienard.CompactCrestGeometry

@[expose] public section

noncomputable section
namespace ClassicalLienard.Cap
open Set Filter Polynomial SparseLienard
open scoped Topology ContDiff

def radialChart (P : ℝ[X]) (m j : ℕ) (b σ t : ℝ) (w : ℝ×ℝ) :=
  (chart P m j b t w).comp (C σ*X)

@[simp] theorem radialChart_eval (P : ℝ[X]) (m j : ℕ) (b σ t x : ℝ) (w : ℝ×ℝ) :
    (radialChart P m j b σ t w).eval x=(chart P m j b t w).eval (σ*x) := by simp [radialChart,eval_comp]

theorem radialChart_smooth (P : ℝ[X]) (m j : ℕ) (b σ : ℝ) :
    SmoothPoly (fun p : ℝ×(ℝ×ℝ) => radialChart P m j b σ p.1 p.2) := by
  let Z : ℝ[X] := C σ*X
  let B := (crestPolynomial m P.leadingCoeff).comp Z
  let V := fun (i : ℕ) (p : ℝ×(ℝ×ℝ)) => C (P.eraseLead.coeff i*p.1^(m-i))*Z^i
  let K := fun p : ℝ×(ℝ×ℝ) => C (p.2.1+p.2.2-b)*Z^(j+2) + C (-p.2.1)*Z^(j+4)
  have eq : (fun p : ℝ×(ℝ×ℝ) => radialChart P m j b σ p.1 p.2)=
      fun p => (B+∑ i∈P.eraseLead.support,V i p)+C (p.1^(m-j))*K p := by
    funext p; apply Polynomial.funext; intro x
    simp only [radialChart_eval,chart_eval,eval_add,eval_mul,eval_C,eval_pow,B,V,K,Z,eval_comp,
      crestPolynomial_eval,eval_finsetSum,eval_X,dilatedRemainder,neg_mul,sub_eq_add_neg]
  rw [eq]
  apply SmoothPoly.add
  · apply SmoothPoly.add (.fixed B)
    apply SmoothPoly.sum; intro i _
    exact .weight _ (by fun_prop) (.fixed _)
  · apply SmoothPoly.weight _ (by fun_prop)
    exact SmoothPoly.add (.weight _ (by fun_prop) (.fixed _)) (.weight _ (by fun_prop) (.fixed _))

theorem radialChart_zero {P : ℝ[X]} {m j : ℕ} (degree : P.natDegree=m) (jm : j < m)
    (even : Even m) (b σ : ℝ) (unit : σ=1 ∨ σ= -1) (w : ℝ×ℝ) :
    radialChart P m j b σ 0 w=crestPolynomial m P.leadingCoeff := by
  apply Polynomial.funext; intro x
  rw [radialChart_eval,chart_zero degree jm,crestPolynomial_eval,crestPolynomial_eval]
  rcases unit with rfl|rfl <;> simp [crest,even.neg_pow]

theorem crestPolynomial_first {m : ℕ} (two : 2 ≤ m) (c x : ℝ) :
    (crestPolynomial m c).derivative.eval x=x*slope m c x := by
  have eq : (crestPolynomial m c).eval=crest m c := funext (crestPolynomial_eval m c)
  have jet := (crestPolynomial m c).hasDerivAt x
  rw [eq] at jet
  exact jet.unique (crest_deriv two c x)

theorem crestPolynomial_bend {m : ℕ} (two : 2 ≤ m) (c : ℝ) :
    (crestPolynomial m c).derivative.derivative.eval 1= -2*(m:ℝ)*c := by
  have eq := funext (crestPolynomial_first two c)
  have atOne := (crestPolynomial m c).derivative.hasDerivAt (1:ℝ)
  rw [eq] at atOne
  have d := (hasDerivAt_id (1:ℝ)).mul ((((hasDerivAt_pow (m-2) (1:ℝ)).const_mul ((m:ℝ)*c))).mul
    ((hasDerivAt_const (1:ℝ) (1:ℝ)).sub (hasDerivAt_pow 2 (1:ℝ))))
  have same := atOne.unique d
  simp [Pi.mul_apply,Pi.sub_apply] at same
  rw [same]; ring

theorem crest_strict {m : ℕ} (two : 2 ≤ m) {c : ℝ} (cp : 0<c) {x : ℝ} (xp : 0≤x) (ne : x≠1) :
    crest m c x<crest m c 1 := by
  obtain ⟨inc,fall,_,_⟩ := crest_geometry two cp
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact inc ⟨xp,lt.le⟩ (right_mem_Icc.mpr zero_le_one) lt
  · exact fall (self_mem_Ici) gt.le gt

theorem regular_chart_crest {P : ℝ[X]} {m j : ℕ} (degree : P.natDegree=m) (two : 2 ≤ m) (jm : j < m)
    (even : Even m) (cp : 0<P.leadingCoeff) (b M σ : ℝ) (unit : σ=1 ∨ σ= -1) {H : ℝ}
    (D : DescendingCuts (crest m P.leadingCoeff) H) :
    ∀ᶠ R : ℝ in atTop, ∀ w∈Icc (-M) M ×ˢ Icc (-M) M,
      Nonempty (RegularCrest (radialChart P m j b σ R⁻¹ w) D.left D.cut) := by
  suffices near : ∀ᶠ t : ℝ in 𝓝 0, ∀ w∈Icc (-M) M ×ˢ Icc (-M) M,
      Nonempty (RegularCrest (radialChart P m j b σ t w) D.left D.cut) from tendsto_inv_atTop_zero.eventually near
  apply compact_regular_crest (isCompact_Icc.prod isCompact_Icc) (radialChart_smooth P m j b σ)
    (radialChart_zero degree jm even b σ unit) zero_lt_one D.beyond ((D.interval.trans D.separated).trans D.finite)
  · intro x hx ne
    simpa only [crestPolynomial_eval] using crest_strict two cp hx.1 ne
  · rw [crestPolynomial_bend two]
    have mp : 0<(m:ℝ) := by exact_mod_cast (by omega : 0 < m)
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) mp) cp
  · intro x hx
    rw [crestPolynomial_first two]
    have mp : 0<(m:ℝ) := by exact_mod_cast (by omega : 0 < m)
    have xp := zero_lt_one.trans hx.1
    exact mul_neg_of_pos_of_neg xp (mul_neg_of_pos_of_neg (mul_pos (mul_pos mp cp) (pow_pos xp _))
      (sub_neg.mpr (one_lt_pow₀ hx.1 (by decide))))

/-- Quantitative absolute height comparison for a later physical reference
and every bounded descending mark. The maximum used here belongs to the
perturbed chart itself and dominates the entire cut. -/
theorem at_actual_maximum {P Q : ℝ[X]} {ε σ h v l cut : ℝ} (F : HalfFlight (field P ε) σ h v)
    (ep : 0<ε) (unit : σ*σ=1) (zero : P.eval 0=0) (radial : ∀ x, Q.eval x=P.eval (σ*x))
    (G : RegularCrest Q l cut) (past : l≤turnRadius P ε σ h) (stop : turnRadius P ε σ h≤cut) :
    h-Q.eval G.radius∈Icc 0 (Real.sqrt ε*cut) := by
  obtain ⟨t,ht,tr,_⟩ := F.unique_turn zero ep
  have eq := F.turnRadius_eq ep unit zero ht (sub_eq_zero.mp tr)
  rw [eq] at past stop
  obtain ⟨x,hx,maxi,nn,loss⟩ := F.prefix_max_at_launch ep unit zero ht (sub_eq_zero.mp tr)
  have left := maxi G.radius ⟨G.pos.le,G.before.le.trans past⟩
  have right := G.maximum x ⟨hx.1,hx.2.trans stop⟩
  simp only [← radial] at left nn loss
  rw [le_antisymm right left] at nn loss
  exact ⟨nn,loss.trans (mul_le_mul_of_nonneg_left stop (Real.sqrt_nonneg _))⟩

end ClassicalLienard.Cap
