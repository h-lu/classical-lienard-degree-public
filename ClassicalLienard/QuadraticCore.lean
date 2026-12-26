module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.Incoming
public import ClassicalLienard.Returns
public import SparseLienard.PreparedIncomingRate
public import SparseLienard.PreparationDilation
import all Mathlib.Basic.Real.Basic

public section

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard
open scoped Topology

@[expose] public section -- compatibility: public reduction
def verticalScale (η L : ℝ) := L^2/η
def strength (η L : ℝ) := (η/L)^2
def quadraticCore (P : ℝ[X]) (η L a : ℝ) := tilt (rescaled P L (verticalScale η L)) a
end -- compatibility: public reduction

theorem core_eval (P : ℝ[X]) (η L a x : ℝ) :
    (quadraticCore P η L a).eval x = verticalScale η L * P.eval (x/L) + a*x := by
  simp [quadraticCore,tilt]

private theorem core_normalization (P : ℝ[X]) {η L : ℝ} (ep : 0 < η) (lp : 0 < L) (a : ℝ) :
    rescaled (tilt P (a*(η/L))) L (verticalScale η L) = quadraticCore P η L a := by
  apply Polynomial.funext; intro x
  rw [core_eval]
  simp only [eval_rescaled,tilt,eval_add,eval_mul,eval_C,eval_X,verticalScale]
  field_simp

theorem core_degree {P : ℝ[X]} {η L : ℝ} (ep : 0 < η) (lp : 0 < L) (a : ℝ) (deg : 1 < P.natDegree) :
    (quadraticCore P η L a).natDegree = P.natDegree := by
  have ds := natDegree_rescaled P lp.ne' (div_pos (sq_pos_of_pos lp) ep).ne'
  exact (tilt_degree (ds ▸ deg) a).trans ds

theorem core_bilateral {P : ℝ[X]} (zero : P.eval 0=0) (slope : P.derivative.eval 0=0)
    (deg : 2 < P.natDegree) (even : Even P.natDegree) (lead : 0 < P.leadingCoeff)
    {η L a h : ℝ} (ep : 0 < η) (lp : 0 < L) (rot : a ∈ Icc (-1) 0) (hp : 0 < h) :
    Bilateral (quadraticCore P η L a) h := by
  let F := quadraticCore P η L a
  have vp : 0 < verticalScale η L := div_pos (sq_pos_of_pos lp) ep
  have degree := core_degree ep lp a (by omega : 1 < P.natDegree)
  have top : 0 < F.leadingCoeff := by
    change 0 < (quadraticCore P η L a).coeff _
    rw [degree, quadraticCore,tilt_coeff (by omega),coeff_rescaled,coeff_natDegree]
    positivity
  have z : F.eval 0 = 0 := by simp [F,core_eval,zero]
  have sl : |F.derivative.eval 0| < 2*Real.sqrt 1 := by
    simp only [F,quadraticCore,tilt,derivative_add,derivative_C_mul_X,eval_add,eval_C,
      derivative_rescaled_eval,zero_div,slope,mul_zero,zero_add,Real.sqrt_one,mul_one]
    exact abs_lt.mpr ⟨by linarith only [rot.1],by linarith only [rot.2]⟩
  intro σ side
  have s : σ=1 ∨ σ= -1 := by simpa using side
  have unit : σ*σ=1 := by rcases s with rfl|rfl <;> norm_num
  obtain ⟨K,T⟩ := even_polynomial_tail (P := F) degree even top s
  exact halfFlight_of_coercive_focus z zero_lt_one sl unit hp
    (tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨K,T⟩)
      ((tendsto_rpow_atTop (by exact_mod_cast (by omega : 0 < P.natDegree))).const_mul_atTop (half_pos top)))

/-- The canonical incoming graph is only used where existence and uniqueness
are proved. -/
private def selectedCurve (P : ℝ[X]) (ε σ h : ℝ) : ℝ → ℝ := by
  classical
  exact if e : ∃ y, IncomingGraph (fun r => P.eval (σ*r)) ε h y then e.choose else 0

private theorem normalized_graph {P : ℝ[X]} (zero : P.eval 0=0) (slope : P.derivative.eval 0=0)
    (deg : 2 < P.natDegree) (even : Even P.natDegree) (lead : 0 < P.leadingCoeff)
    {ρ a σ : ℝ} (rp : 0 < ρ) (rot : a ∈ Icc (-1) 0) (side : σ=1 ∨ σ= -1) (h : ℝ) :
    let Q := tilt P (a*ρ)
    IncomingGraph (fun r => Q.eval (σ*r)) (ρ^2) h (selectedCurve Q (ρ^2) σ h) := by
  let Q := tilt P (a*ρ)
  have d : Q.natDegree = P.natDegree := tilt_degree (by omega) _
  have top : 0 < Q.leadingCoeff := by
    change 0 < (tilt P (a*ρ)).coeff Q.natDegree
    rwa [d,tilt_coeff (by omega),coeff_natDegree]
  have focus : |Q.derivative.eval 0| < 2*Real.sqrt (ρ^2) := by
    simp only [Q,tilt,derivative_add,derivative_C_mul_X,eval_add,slope,zero_add,eval_C,
      Real.sqrt_sq rp.le,abs_mul,abs_of_pos rp]
    exact mul_lt_mul_of_pos_right (abs_lt.mpr ⟨by linarith only [rot.1],by linarith only [rot.2]⟩) rp
  obtain ⟨_,T⟩ := even_polynomial_tail (P := Q) d even top side
  obtain ⟨F⟩ := incoming_family_of_focus (P := Q) (by simpa [Q] using zero) focus (sq_pos_of_pos rp)
    (by rcases side with rfl|rfl <;> norm_num : σ*σ=1) (half_pos top)
    (by exact_mod_cast deg : (2:ℝ) < P.natDegree) T
  have e : ∃ y, IncomingGraph (fun r => Q.eval (σ*r)) (ρ^2) h y := ⟨_,F.solves h⟩
  change IncomingGraph (fun r => Q.eval (σ*r)) (ρ^2) h (selectedCurve Q (ρ^2) σ h)
  simpa only [selectedCurve,dite_eq_left e] using e.choose_spec

/-- Positive magnitude of the incoming axis hit from the physical ordinate S·h. -/
def coreIncoming (P : ℝ[X]) (η L a σ h : ℝ) :=
  -verticalScale η L * (selectedCurve (tilt P (a*(η/L))) (strength η L) σ h) 0

theorem core_incoming_mark {P : ℝ[X]} (zero : P.eval 0=0) (slope : P.derivative.eval 0=0)
    (deg : 2 < P.natDegree) (even : Even P.natDegree) (lead : 0 < P.leadingCoeff)
    {η L a σ : ℝ} (ep : 0 < η) (lp : 0 < L) (rot : a ∈ Icc (-1) 0) (side : σ=1 ∨ σ= -1) (h : ℝ) :
    0 < coreIncoming P η L a σ h ∧ PhysicalIncomingMark (quadraticCore P η L a) σ
      (verticalScale η L*h) (-coreIncoming P η L a σ h) := by
  let Q := tilt P (a*(η/L))
  have vp : 0 < verticalScale η L := div_pos (sq_pos_of_pos lp) ep
  have d : Q.natDegree = P.natDegree := tilt_degree (by omega) _
  have top : 0 < Q.leadingCoeff := by
    change 0 < (tilt P _).coeff Q.natDegree; rwa [d,tilt_coeff (by omega),coeff_natDegree]
  obtain ⟨_,T⟩ := even_polynomial_tail (P := Q) d even top side
  have G := normalized_graph zero slope deg even lead (div_pos ep lp) rot side h
  have neg := G.graph.below 0 self_mem_Ici
  simp only [mul_zero,tilt_eval_zero,zero] at neg
  have rat : L/verticalScale η L=η/L := by unfold verticalScale; field_simp
  have sc := (show IncomingGraph (fun x => Q.eval (σ*x)) ((L/verticalScale η L)^2) h
    (selectedCurve Q (strength η L) σ h) by rw [rat]; exact G).unit_mark_under_scaling lp vp
    (by rcases side with rfl|rfl <;> norm_num) (half_pos top)
    (by exact_mod_cast (by omega : 1 < P.natDegree) : (1:ℝ) < P.natDegree) T
  rw [show rescaled Q L (verticalScale η L) = quadraticCore P η L a from core_normalization P ep lp a] at sc
  exact ⟨mul_pos_of_neg_of_neg (neg_lt_zero.mpr vp) neg,by simpa only [coreIncoming,neg_mul,neg_neg] using sc⟩

@[expose] public section -- compatibility: public reduction
abbrev CoreParameter := ℝ × Icc (-1:ℝ) 0
/-- Large L, uniformly in every admissible coefficient a, including both endpoints. -/
def coreFilter : Filter CoreParameter := comap Prod.fst atTop
end -- compatibility: public reduction

private theorem core_loss {P : ℝ[X]} (zero : P.eval 0=0) (slope : P.derivative.eval 0=0)
    (deg : 2 < P.natDegree) (even : Even P.natDegree) (lead : 0 < P.leadingCoeff)
    {η σ w : ℝ} (ep : 0 < η) (side : σ=1 ∨ σ= -1) (wp : 0 < w)
    (floor : ∀ r≥0, 0 ≤ P.eval (σ*r)) :
    Tendsto (fun p : CoreParameter => (coreIncoming P η p.1 p.2 σ (-w)-verticalScale η p.1*w) /
      (verticalScale η p.1*strength η p.1)) coreFilter (𝓝 (radialMass (fun r => P.eval (σ*r)) (-w))) := by
  let q := fun r : ℝ => P.eval (σ*r)
  let ρ := fun p : CoreParameter => η/p.1
  let δ := fun p : CoreParameter => (p.2 : ℝ)*ρ p
  let ε := fun p : CoreParameter => strength η p.1
  let Y := fun p : CoreParameter => selectedCurve (tilt P (δ p)) (ε p) σ (-w)
  have sc : Tendsto (fun p : CoreParameter => p.1) coreFilter atTop := tendsto_comap
  have pos := sc.eventually (eventually_gt_atTop (0:ℝ))
  have ratio : Tendsto ρ coreFilter (𝓝 0) := tendsto_const_nhds.div_atTop sc
  have small : Tendsto δ coreFilter (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using ratio.neg) ratio
    all_goals filter_upwards [pos] with p lp; dsimp [δ,ρ]; nlinarith only
      [mul_nonneg (show 0 ≤ (p.2:ℝ)+1 by linarith only [p.2.2.1]) (div_pos ep lp).le,
       mul_nonpos_of_nonpos_of_nonneg p.2.2.2 (div_pos ep lp).le,(div_pos ep lp).le]
  have qc : Continuous q := P.continuous.comp (continuous_const.mul continuous_id)
  obtain ⟨K,T⟩ := even_polynomial_tail rfl even lead side
  have dr : (2:ℝ) < P.natDegree := by exact_mod_cast deg
  obtain ⟨M,_,control⟩ := relative_monomial_below (m:=1) qc (neg_nonpos.mpr wp.le)
    (fun r hr => lt_of_lt_of_le (neg_lt_zero.mpr wp) (floor r hr)) (half_pos lead) (by norm_num; linarith : (1:ℝ) ≤ P.natDegree) T
  let : coreFilter.IsCountablyGenerated := inferInstanceAs (comap (Prod.fst : CoreParameter → ℝ) atTop).IsCountablyGenerated
  have mass := incoming_mass_limit (f := fun r : ℝ => σ*r) (l := coreFilter) (y := Y) qc (continuous_const.mul continuous_id : Continuous (fun r : ℝ => σ*r))
    (neg_nonpos.mpr wp.le) (neg_lt_zero.mpr wp) floor (half_pos lead) dr T (M := M)
    (fun r hr => by rcases side with rfl|rfl <;> simpa [abs_of_nonneg hr] using control r hr)
    small (by simpa [ε,ρ,strength] using ratio.pow 2 : Tendsto ε coreFilter (𝓝 0))
    (pos.mono (fun p lp => sq_pos_of_pos (div_pos ep lp))) (by
      filter_upwards [pos] with p lp
      simpa only [tilt,eval_add,eval_mul,eval_C,eval_X,q,Y,ε,δ,ρ,strength] using
        normalized_graph zero slope deg even lead (div_pos ep lp) p.2.2 side (-w))
  apply mass.congr'
  filter_upwards [pos] with p lp
  have vz : verticalScale η p.1 ≠ 0 := (div_pos (sq_pos_of_pos lp) ep).ne'
  change (-w-Y p 0)/ε p = (-verticalScale η p.1*Y p 0-verticalScale η p.1*w)/(verticalScale η p.1*ε p)
  field_simp; ring

/-- Proposition 3.1(iii) on the physical polynomial, with simultaneous uniformity
in the linear coefficient. Both incoming magnitudes are certified by core_incoming_mark. -/
theorem core_negative_comparison {P : ℝ[X]} (zero : P.eval 0=0) (slope : P.derivative.eval 0=0)
    (deg : 2 < P.natDegree) (even : Even P.natDegree) (lead : 0 < P.leadingCoeff)
    {η w : ℝ} (ep : 0 < η) (wp : 0 < w) (floor : ∀ x, 0 ≤ P.eval x) :
    Tendsto (fun p : CoreParameter => (coreIncoming P η p.1 p.2 1 (-w) - coreIncoming P η p.1 p.2 (-1) (-w)) /
      (verticalScale η p.1*strength η p.1)) coreFilter
      (𝓝 (radialMass (fun r => P.eval (1*r)) (-w) - radialMass (fun r => P.eval (-1*r)) (-w))) := by
  have m (σ : ℝ) (s : σ=1 ∨ σ= -1) := core_loss zero slope deg even lead ep s wp (fun r _ => floor (σ*r))
  convert! (m 1 (.inl rfl)).sub (m (-1) (.inr rfl)) using 2 with p
  ring

end ClassicalLienard
