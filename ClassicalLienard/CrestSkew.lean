module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.MovingCrest

@[expose] public section

noncomputable section
namespace ClassicalLienard.Cap
open Set Filter Polynomial SparseLienard
open scoped Topology
set_option maxHeartbeats 700000

/-- Odd part in the signed physical coordinate, with its original degree. -/
def oddBlock (P : ℝ[X]) : ℝ[X] := C (1/2 : ℝ)*(P-rescaled P (-1) 1)

theorem oddBlock_eval (P : ℝ[X]) (x : ℝ) :
    (oddBlock P).eval x=(P.eval x-P.eval (-x))/2 := by simp [oddBlock]; ring

theorem oddBlock_coeff (P : ℝ[X]) (i : ℕ) :
    (oddBlock P).coeff i=if Odd i then P.coeff i else 0 := by
  rw [oddBlock,coeff_C_mul,coeff_sub,coeff_rescaled]
  rcases Nat.even_or_odd i with par|par
  · simp [Nat.not_odd_iff_even.mpr par,par.neg_one_pow]
  · simp [par,par.neg_one_pow]; ring

theorem oddBlock_degree {P : ℝ[X]} {j : ℕ} (jo : Odd j) (nz : P.coeff j≠0)
    (high : ∀ i, j < i → Odd i → P.coeff i=0) :
    (oddBlock P).natDegree=j ∧ (oddBlock P).leadingCoeff=P.coeff j := by
  have hit : (oddBlock P).coeff j=P.coeff j := by simp [oddBlock_coeff,jo]
  have eq := le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => by
    rw [oddBlock_coeff]; split_ifs with odd; exact high i hi odd; rfl)) (le_natDegree_of_ne_zero (hit ▸ nz))
  exact ⟨eq,by simpa only [leadingCoeff,eq] using hit⟩

def oddJet (P : ℝ[X]) (j : ℕ) (b t : ℝ) (w : ℝ×ℝ) (x : ℝ) :=
  b*x^j+((w.1+w.2-b)*x^(j+2)-w.1*x^(j+4))+dilatedRemainder (oddBlock P).eraseLead j t x

theorem chart_difference {P : ℝ[X]} {m j : ℕ} (degree : P.natDegree=m) (jm : j < m)
    (even : Even m) (jo : Odd j) (jp : 0<j) (nz : P.coeff j≠0) (high : ∀ i, j < i → Odd i → P.coeff i=0)
    {R : ℝ} (rp : 0<R) (w : ℝ×ℝ) (x : ℝ) :
    R^(m-j)*((chart P m j (P.coeff j) R⁻¹ w).eval x-(chart P m j (P.coeff j) R⁻¹ w).eval (-x))=
      2*oddJet P j (P.coeff j) R⁻¹ w x := by
  let O := oddBlock P
  obtain ⟨deg,lead⟩ := oddBlock_degree jo nz high
  have erased : O.eraseLead.natDegree<j := by have := O.eraseLead_natDegree_le; change O.natDegree=j at deg; omega
  have dec := O.eraseLead_add_C_mul_X_pow
  rw [deg,lead] at dec
  have obs := congrArg (eval (R*x)) dec
  simp only [eval_add,eval_mul,eval_C,eval_X,eval_pow,O,oddBlock_eval] at obs
  rw [oddJet,dilatedRemainder_inverse erased.le rp]
  let b := P.coeff j
  have p₁ := chart_scale degree jm rp b x w
  have p₂ := chart_scale degree jm rp b (-x) w
  have odd₂ : Odd (j+2) := jo.add_even (by decide +kernel)
  have odd₄ : Odd (j+4) := jo.add_even (by decide +kernel)
  have even₂ : Even (m+2) := even.add (by decide +kernel)
  have ident : R^m*((chart P m j b R⁻¹ w).eval x-(chart P m j b R⁻¹ w).eval (-x))=
      P.eval (R*x)-P.eval (-(R*x))+2*((w.1+w.2-b)/R^2*(R*x)^(j+2)-w.1/R^4*(R*x)^(j+4)) := by
    rw [mul_sub,p₁,p₂,mul_neg]
    simp only [exterior,eval_add,eval_monomial,odd₂.neg_pow,odd₄.neg_pow,even₂.neg_pow]
    ring
  apply (mul_left_cancel₀ (pow_ne_zero j rp.ne'))
  rw [← mul_assoc,← pow_add,show j+(m-j)=m by omega,ident]
  rw [show P.eval (R*x)-P.eval (-(R*x))=2*((oddBlock P).eraseLead.eval (R*x)+b*(R*x)^j) by
    dsimp only [b]; linarith only [obs]]
  simp only [mul_pow,pow_add]
  dsimp only [b]
  field_simp [rp.ne']; ring

theorem oddJet_at_peak {P : ℝ[X]} {j : ℕ} (jp : 0<j) (jo : Odd j)
    (nz : P.coeff j≠0) (high : ∀ i, j < i → Odd i → P.coeff i=0) (w : ℝ×ℝ) :
    oddJet P j (P.coeff j) 0 w 1=w.2 := by
  obtain ⟨deg,_⟩ := oddBlock_degree jo nz high
  have below : (oddBlock P).eraseLead.natDegree<j := by have := (oddBlock P).eraseLead_natDegree_le; omega
  simp only [oddJet,dilatedRemainder_zero below,one_pow,mul_one,add_zero]; ring

/-- The moving maximum may be taken on either side. Compactness localizes
all maximizers at one, uniformly in the two controls, so the antisymmetric
perturbation has the same leading value at both extrema. -/
theorem oddJet_at_maxima {P : ℝ[X]} {m j : ℕ} (degree : P.natDegree=m) (two : 2 ≤ m) (jm : j < m)
    (even : Even m) (jo : Odd j) (jp : 0<j) (cp : 0<P.leadingCoeff) (nz : P.coeff j≠0)
    (high : ∀ i, j < i → Odd i → P.coeff i=0) (M σ : ℝ) (side : σ=1 ∨ σ= -1) {H : ℝ}
    (D : DescendingCuts (crest m P.leadingCoeff) H) {η : ℝ} (ep : 0<η) :
    ∀ᶠ R : ℝ in atTop, ∀ w∈Icc (-M) M ×ˢ Icc (-M) M,
      ∀ G : RegularCrest (radialChart P m j (P.coeff j) σ R⁻¹ w) D.left D.cut,
        |oddJet P j (P.coeff j) R⁻¹ w G.radius-w.2|<η := by
  let b := P.coeff j
  let K := Icc (-M) M ×ˢ Icc (-M) M
  let E := fun t w => radialChart P m j b σ t w
  have v : Continuous (fun z : ℝ×((ℝ×ℝ)×ℝ) => (E z.1 z.2.1).eval z.2.2) := by
    simp only [E,radialChart_eval,chart_eval,crest,dilatedRemainder]; fun_prop
  have v₁ : Continuous (fun z : ℝ×((ℝ×ℝ)×ℝ) => (E z.1 z.2.1).eval 1) := by
    simp only [E,radialChart_eval,chart_eval,crest,dilatedRemainder]; fun_prop
  have jet : Continuous (fun z : ℝ×((ℝ×ℝ)×ℝ) => |oddJet P j b z.1 z.2.1 z.2.2-z.2.1.2|) := by
    unfold oddJet dilatedRemainder; fun_prop
  have all : ∀ᶠ t : ℝ in 𝓝 0, ∀ a∈K ×ˢ Icc 0 D.cut,
      |oddJet P j b t a.1 a.2-a.1.2|<η ∨ (E t a.1).eval a.2<(E t a.1).eval 1 := by
    apply ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).eventually_forall_of_forall_eventually
    rintro ⟨w,x⟩ ⟨_,hx⟩
    by_cases eq : x=1
    · subst x
      exact (jet.continuousAt.eventually_lt continuousAt_const (by
        simpa only [b,oddJet_at_peak jp jo nz high,sub_self,abs_zero] using ep)).mono (fun _ => Or.inl)
    · apply (v.continuousAt.eventually_lt v₁.continuousAt (by
        simpa only [E,radialChart_zero degree jm even b σ side,crestPolynomial_eval] using crest_strict two cp hx.1 eq)).mono
      exact fun _ => Or.inr
  have dc := D.beyond.trans ((D.interval.trans D.separated).trans D.finite)
  filter_upwards [tendsto_inv_atTop_zero.eventually all] with R bound
  intro w hw G
  exact (bound (w,G.radius) ⟨hw,⟨G.pos.le,(G.before.trans ((D.interval.trans D.separated).trans D.finite)).le⟩⟩).resolve_right
    ((G.maximum 1 ⟨zero_le_one,dc.le⟩).not_gt)

end ClassicalLienard.Cap
