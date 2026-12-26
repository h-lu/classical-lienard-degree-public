module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.IncomingDepthSign
public import SparseLienard.IncomingScaling
public import SparseLienard.PhysicalIncomingRay
public import SparseLienard.DepthConvergence

@[expose] public section

/-! Negative signed tests on the two actual infinite incoming rays of
one classical polynomial field. The lower odd perturbation may vary
throughout a bounded interval. -/
noncomputable section
namespace SparseLienard
open MeasureTheory Polynomial Set Filter Hilbert16Target
open scoped Topology

private theorem depth_weight {P E : ℝ[X]} {d : ℕ} {c H : ℝ}
    (hp : 0<H) (ep : ∀ r≥0, 0≤E.eval r) (cp : 0<c) (tail : ∀ r≥1, c*r^d≤E.eval r)
    (deg : P.natDegree<d) : ∃ M>0, ∀ r≥0, |P.eval r|≤M*(H+E.eval r) := by
  obtain ⟨K,large⟩ := ((eventually_ge_atTop (1:ℝ)).and (polynomial_remainder_on_tail deg cp)).exists_forall_of_atTop
  obtain ⟨A,core⟩ := (isCompact_Icc (a := (0:ℝ)) (b := K)).exists_bound_of_continuousOn P.continuous.continuousOn
  let M := max 1 (A/H)
  have one : 1≤M := le_max_left _ _
  have mp := zero_lt_one.trans_le one
  refine ⟨M,mp,?_⟩
  intro r rp
  have den := ep r rp
  rcases le_total r K with low|high
  · have scale := (div_le_iff₀ hp).mp (le_max_right 1 (A/H))
    exact (core r ⟨rp,low⟩).trans (by dsimp only [M] at *; linarith only [scale,mul_nonneg mp.le den])
  · exact (large r high).2.trans ((tail r (large r high).1).trans
      ((le_add_of_nonneg_left hp.le).trans (le_mul_of_one_le_left (add_nonneg hp.le den) one)))

private theorem depth_mass_integrable {E : ℝ[X]} {d : ℕ} {c H : ℝ} (hd : 2<d)
    (hp : 0<H) (ep : ∀ r≥0, 0≤E.eval r) (cp : 0<c) (tail : ∀ r≥1, c*r^d≤E.eval r) :
    IntegrableOn (fun r : ℝ => r/(H+E.eval r)) (Ioi 0) := by
  have cont := (continuousOn_id (s := Ici (0:ℝ))).div (continuousOn_const.add E.continuous.continuousOn)
    (fun r hr => (add_pos_of_pos_of_nonneg hp (ep r hr)).ne')
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ)≤1)]
  refine IntegrableOn.union ((cont.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_
  have expo : (1:ℝ)-d < -1 := by exact_mod_cast (show (1:ℤ)-d < -1 by omega)
  apply ((integrableOn_Ioi_rpow_of_lt expo zero_lt_one).const_mul c⁻¹).mono'
    (measurable_id.div (measurable_const.add E.continuous.measurable)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1:ℝ)))] with r hr
  have one : 1≤r := (show 1<r from hr).le
  have rp := zero_lt_one.trans_le one
  have den := add_pos_of_pos_of_nonneg hp (ep r rp.le)
  change |r/(H+E.eval r)|≤c⁻¹*r^((1:ℝ)-d)
  rw [abs_of_pos (div_pos rp den),Real.rpow_sub rp,Real.rpow_one,Real.rpow_natCast]
  apply (div_le_div_of_nonneg_left rp.le (mul_pos cp (pow_pos rp _)) (by linarith only [tail r one,hp])).trans_eq
  simp only [div_eq_mul_inv,mul_inv_rev]; ring

/-- An actual incoming intercept, accompanied by its oriented physical
time trajectory and prescribed limiting ordinate. -/
def PhysicalIncomingMark (P : ℝ[X]) (σ h b : ℝ) : Prop :=
  ∃ T>0, ∃ γ : ℝ → Plane, IsIntegralCurveOn γ (fun _ z => σ • fieldValue (field P 1) z) (Ioc (-T) 0) ∧
    γ 0=axis b ∧ StrictAntiOn (fun t => σ*γ t 0) (Ioc (-T) 0) ∧
    Tendsto (fun t => σ*γ t 0) (𝓝[>] (-T)) atTop ∧ Tendsto (fun t => γ t 1) (𝓝[>] (-T)) (𝓝 h)

/-- The unit-restoring classical primitive after diagonal scaling.
The odd remainder can have any bounded coefficient. -/
def depthTestPolynomial (E Q R : ℝ[X]) (t v b : ℝ) := C v⁻¹*(E+C t*Q+C (b*t^2)*R)

theorem classical_negative_depth_sign {E Q R : ℝ[X]} {d : ℕ} {c H B : ℝ}
    (hd : 2<d) (hp : 0<H) (bn : 0≤B) (cp : 0<c) (ep : ∀ r≥0, 0≤E.eval r)
    (tail : ∀ r≥1, c*r^d≤E.eval r) (dq : Q.natDegree<d) (dr : R.natDegree<d)
    (ee : ∀ r, E.eval (-r)=E.eval r) (oq : ∀ r, Q.eval (-r)= -Q.eval r) (orr : ∀ r, R.eval (-r)= -R.eval r)
    (ed : X^2∣E) (qd : X^2∣Q) (rd : X^2∣R) (nonzero : depthIntegral E.eval Q.eval H≠0) :
    ∃ T>0, ∀ t∈Ioo (0:ℝ) T, ∀ v∈Ioc (0:ℝ) t, ∀ b : ℝ, |b|≤B →
      let P := depthTestPolynomial E Q R t v b
      ∃ bp bm : ℝ, PhysicalIncomingMark P 1 (-H/v) bp ∧ PhysicalIncomingMark P (-1) (-H/v) bm ∧
        0<depthIntegral E.eval Q.eval H*(bp-bm) := by
  obtain ⟨A,ap,qbound⟩ := depth_weight hp ep cp tail dq
  obtain ⟨C',cpos,rbound⟩ := depth_weight hp ep cp tail dr
  have bcn : 0≤B*C' := mul_nonneg bn cpos.le
  obtain ⟨T,tp,sgn⟩ := incoming_depth_sign hp (add_nonneg ap.le bcn) bcn E.continuous.measurable
    Q.continuous.measurable (fun r hr => le_add_of_nonneg_right (ep r hr)) (depth_mass_integrable hd hp ep cp tail) nonzero
  refine ⟨min 1 T,lt_min zero_lt_one tp,?_⟩
  intro t ht v hv b bb
  let P := depthTestPolynomial E Q R t v b
  let Δ := fun r => t*Q.eval r+b*t^2*R.eval r
  have tpos := ht.1
  have small : t≤1 := (ht.2.trans_le (min_le_left _ _)).le
  have vp := hv.1
  have dplus (r : ℝ) : P.eval (1*r)=(E.eval r+Δ r)/v := by
    simp only [P,depthTestPolynomial,Δ,eval_mul,eval_add,eval_C,one_mul,div_eq_inv_mul]; ring
  have dminus (r : ℝ) : P.eval (-1*r)=(E.eval r-Δ r)/v := by
    simp only [P,depthTestPolynomial,Δ,neg_one_mul,eval_mul,eval_add,eval_C,ee,oq,orr,div_eq_inv_mul]; ring
  have divisible : X^2∣P := dvd_mul_of_dvd_right (dvd_add (dvd_add ed (dvd_mul_of_dvd_right qd _)) (dvd_mul_of_dvd_right rd _)) _
  obtain ⟨K,large⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((polynomial_remainder_on_tail dq (show 0<c/(4*(t+1)) by positivity)).and
    (polynomial_remainder_on_tail dr (show 0<c/(4*(|b| *t^2+1)) by positivity)))).exists_forall_of_atTop
  have tall (r : ℝ) (kr : K≤r) : (c/(2*v))*r^(d:ℝ)≤P.eval (1*r) ∧ (c/(2*v))*r^(d:ℝ)≤P.eval (-1*r) := by
    obtain ⟨one,hq,hr⟩ := large r kr
    have rp := zero_le_one.trans one
    have absD : |Δ r|≤c/2*r^d := by
      apply (abs_add_le _ _).trans
      simp only [abs_mul,abs_of_pos tpos,abs_of_nonneg (sq_nonneg t)]
      have q := mul_le_mul_of_nonneg_left hq tpos.le
      have w := mul_le_mul_of_nonneg_left hr (mul_nonneg (abs_nonneg b) (sq_nonneg t))
      have v1 : t/(t+1)≤1 := (div_le_one (by positivity)).mpr (by linarith)
      have v2 : |b| *t^2/(|b| *t^2+1)≤1 := (div_le_one (by positivity)).mpr (by linarith)
      calc
        _ ≤ t*(c/(4*(t+1))*r^d)+(|b| *t^2)*(c/(4*(|b| *t^2+1))*r^d) := add_le_add q w
        _ = (t/(t+1)+|b| *t^2/(|b| *t^2+1))*(c/4*r^d) := by simp only [div_eq_mul_inv,mul_inv_rev]; ring
        _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right (add_le_add v1 v2) (show 0≤c/4*r^d by positivity)]
    rw [dplus,dminus,Real.rpow_natCast]; obtain ⟨l,h⟩ := abs_le.mp absD
    constructor <;> rw [le_div_iff₀ vp] <;> field_simp <;>
      linarith only [tail r one,l,h]
  have tc : 0<c/(2*v) := by positivity
  have hd' : (2:ℝ)<d := by exact_mod_cast hd
  obtain ⟨y,Y⟩ := incoming_graph_exists divisible zero_lt_one (by norm_num : (1:ℝ)*1=1) tc hd' (fun r hr => (tall r hr).1) (-H/v)
  obtain ⟨z,Z⟩ := incoming_graph_exists divisible zero_lt_one (by norm_num : (-1:ℝ)*(-1)=1) tc hd' (fun r hr => (tall r hr).2) (-H/v)
  have plus : IncomingGraph (fun r => E.eval r+Δ r) (v^2) (-H) (fun r => v*y r) := by
    have scaled := Y.rescale (A := 1) zero_lt_one vp
    have ev (x : ℝ) : P.eval x=(E.eval x+Δ x)/v := by simpa only [one_mul] using dplus x
    simpa only [div_one,ev,mul_div_cancel₀ _ vp.ne',one_mul,mul_div_cancel_left₀ _ vp.ne'] using scaled
  have minus : IncomingGraph (fun r => E.eval r-Δ r) (v^2) (-H) (fun r => v*z r) := by
    have scaled := Z.rescale (A := 1) zero_lt_one vp
    simpa only [div_one,dminus,mul_div_cancel₀ _ vp.ne',one_mul,mul_div_cancel_left₀ _ vp.ne'] using scaled
  have estimate (r : ℝ) (hr : 0≤r) : |b*t^2*R.eval r|≤B*C'*t^2*(H+E.eval r) := by
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg t)]
    linarith only [mul_le_mul (mul_le_mul_of_nonneg_right bb (sq_nonneg t)) (rbound r hr) (abs_nonneg _)
      (mul_nonneg bn (sq_nonneg t))]
  have test := sgn t ⟨tpos,ht.2.trans_le (min_le_right _ _)⟩ (v^2) ⟨sq_pos_of_pos vp,pow_le_pow_left₀ vp.le hv.2 2⟩
    Δ _ _ (by unfold Δ; fun_prop) (by
      intro r hr; apply (abs_add_le _ _).trans; rw [abs_mul,abs_of_pos tpos]
      have tl : t^2≤t := by nlinarith only [mul_le_mul_of_nonneg_left small tpos.le]
      have nn := add_nonneg hp.le (ep r hr)
      linarith only [mul_le_mul_of_nonneg_left (qbound r hr) tpos.le,estimate r hr,
        mul_le_mul_of_nonneg_right tl (mul_nonneg bcn nn)])
    (by intro r hr; simpa only [Δ,add_sub_cancel_left] using estimate r hr) plus minus
  have mark {σ : ℝ} (unit : σ*σ=1) {f : ℝ → ℝ} (G : IncomingGraph (fun x => P.eval (σ*x)) 1 (-H/v) f)
      (growth : ∀ r≥K, (c/(2*v))*r^(d:ℝ)≤P.eval (σ*r)) : PhysicalIncomingMark P σ (-H/v) (f 0) := by
    obtain ⟨time,pos,path,_,curve,axisHit,mono,_,infty,term⟩ := G.physical_ray unit zero_le_one tc (by linarith only [hd'] : (1:ℝ)<d) growth
    exact ⟨time,pos,path,curve,axisHit,mono,infty,term⟩
  refine ⟨y 0,z 0,mark (by norm_num) Y (fun r hr => (tall r hr).1),
    mark (by norm_num) Z (fun r hr => (tall r hr).2),?_⟩
  apply pos_of_mul_pos_right (a := v) _ vp.le
  linarith only [test]

end SparseLienard
