module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48FoldTails
public import SparseLienard.R48FoldAscent
public import SparseLienard.OrdinaryBalance

@[expose] public section

/-! On each fixed primitive, the M1 residual tends to its ordinary tail
difference uniformly over the two bounded terminal coefficients. -/
noncomputable section
namespace SparseLienard.R48Fold
open Filter Set Polynomial
open scoped Topology

def ascentResidual {P : ℝ[X]} {a l r : ℝ} (A : AscendingMark P 1 a l r) : ℝ :=
  lowerHit (field P 1) 1 A.height-lowerHit (field P 1) (-1) A.height

theorem ascent_residual_limit {ι : Type*} {f : Filter ι} {P : ℝ[X]} {d : ℕ} (hd : 3≤d)
    (ed : Even d) (degree : P.natDegree=d) (cp : 0<P.leadingCoeff) (dvd : X^2∣P)
    {a l r M : ℝ} (ap : 0<a) (ar : a≤r) (rr : r≤1) {R u v : ι → ℝ}
    (large : Tendsto R f atTop) (bounded : ∀ᶠ i in f, u i∈Icc (-M) M ∧ v i∈Icc (-M) M)
    (A : ∀ i, AscendingMark (extension P d P.leadingCoeff (R i) (u i) (v i)) 1 (R i*a) (R i*l) (R i*r)) :
    Tendsto (fun i => ascentResidual (A i)) f (𝓝 (ordinaryGap P 1)) := by
  let F := fun i => extension P d P.leadingCoeff (R i) (u i) (v i)
  obtain ⟨c,pos,K,_,tails⟩ := extension_power_cut (by omega : 2≤d) ed degree cp M
  have radial := large.eventually_gt_atTop 0
  have travel := large.atTop_mul_const ap
  have grow : Tendsto (fun i => (F i).eval (R i*a)) f atTop := by
    apply tendsto_atTop_mono' f _ (tendsto_const_nhds.pos_mul_atTop pos ((tendsto_pow_atTop (by omega : d≠0)).comp travel))
    filter_upwards [travel.eventually_ge_atTop K,radial,bounded] with i cut rp uv
    have val := (tails _ cut 1 (.inl rfl)).2 (R i) (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (ar.trans rr) rp.le)
      (u i) uv.1 (v i) uv.2
    simpa only [F,one_mul,id_eq,Function.comp_apply] using val
  have cut (q σ : ℝ) (qr : q≤1) (side : σ=1 ∨ σ= -1) :
      ∀ᶠ i in f, ∀ x∈Icc K (R i*q), c*x^(d:ℝ)≤(F i).eval (σ*x) := by
    filter_upwards [radial,bounded] with i rp uv
    intro x hx
    have xr := hx.2.trans (show R i*q≤R i by simpa only [mul_one] using mul_le_mul_of_nonneg_left qr rp.le)
    simpa only [F,Real.rpow_natCast] using (tails x hx.1 σ side).2 _ xr _ uv.1 _ uv.2
  apply ascending_mark_gap_limit A dvd zero_lt_one pos (by exact_mod_cast (show 2<d by omega) : (2:ℝ)<d)
    (fun i => ((double_zero_iff _).mp (extension_double_zero dvd (by omega : 2≤d) ..)).1)
  · intro σ side x hx
    simpa only [Real.rpow_natCast] using (tails x hx σ (by simpa only [mem_insert_iff,mem_singleton_iff] using side)).1
  · simpa only [one_mul] using cut a 1 (ar.trans rr) (.inl rfl)
  · simpa only [neg_one_mul] using cut r (-1) rr (.inr rfl)
  · exact grow
  · intro σ side k kp
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro η ep
    filter_upwards [large.eventually (extension_local (P := P) d P.leadingCoeff M k ep),bounded] with i close uv
    intro x hx
    have loc : σ*x∈Icc (-k) k := by
      rcases (show σ=1 ∨ σ= -1 by simpa only [mem_insert_iff,mem_singleton_iff] using side) with rfl|rfl <;>
        rcases hx with ⟨_,_⟩ <;> constructor <;> linarith
    simpa only [F,Real.dist_eq,abs_sub_comm (P.eval _)] using close _ uv.1 _ uv.2 _ loc

theorem uniform_ascent_residual {P : ℝ[X]} {d : ℕ} (hd : 3≤d) (ed : Even d) (degree : P.natDegree=d)
    (cp : 0<P.leadingCoeff) (dvd : X^2∣P) {a l r : ℝ} (ap : 0<a) (ar : a≤r) (rr : r≤1)
    (M : ℝ) {η : ℝ} (ep : 0<η) :
    ∀ᶠ R : ℝ in atTop, ∀ u∈Icc (-M) M, ∀ v∈Icc (-M) M,
      ∀ A : AscendingMark (extension P d P.leadingCoeff R u v) 1 (R*a) (R*l) (R*r),
        |ascentResidual A-ordinaryGap P 1|<η := by
  by_contra no
  rw [eventually_atTop] at no
  push Not at no
  choose R large u hu v hv A bad using fun n : ℕ => no (n:ℝ)
  have escape : Tendsto R atTop atTop := tendsto_atTop_mono large tendsto_natCast_atTop_atTop
  have limit := ascent_residual_limit hd ed degree cp dvd ap ar rr escape (.of_forall fun i => ⟨hu i,hv i⟩) A
  obtain ⟨n,close⟩ := (Metric.tendsto_nhds.mp limit η ep).exists
  exact (bad n).not_gt (by simpa only [Real.dist_eq] using close)

/-- At either endpoint of an ordinary coefficient bracket every sufficiently
large physical fold, on the whole bounded odd-coefficient rectangle, has
the prescribed turning radii and the strict endpoint sign of its M1 residual. -/
theorem ascent_residual_face {P : ℝ[X]} {d : ℕ} (hd : 3≤d) (ed : Even d) (degree : P.natDegree=d)
    (cp : 0<P.leadingCoeff) (dvd : X^2∣P) {l a r : ℝ} (lp : 0<l) (la : l<a) (ar : a<r) (rr : r≤1)
    (M : ℝ) (nz : ordinaryGap P 1≠0) :
    ∀ᶠ R : ℝ in atTop, ∀ u∈Icc (-M) M, ∀ v∈Icc (-M) M,
      ∃ A : AscendingMark (extension P d P.leadingCoeff R u v) 1 (R*a) (R*l) (R*r),
        0<ordinaryGap P 1*ascentResidual A := by
  filter_upwards [extension_ascending_mark (by omega : 2≤d) ed degree cp dvd lp la ar rr M zero_lt_one,
    uniform_ascent_residual hd ed degree cp dvd (lp.trans la) ar.le rr M (abs_pos.mpr nz)] with R existsA uniform
  intro u hu v hv
  obtain ⟨A,_⟩ := existsA u hu v hv
  obtain ⟨lower,upper⟩ := abs_lt.mp (uniform u hu v hv A)
  refine ⟨A,?_⟩
  rcases lt_or_gt_of_ne nz with neg|pos
  · rw [abs_of_neg neg] at upper
    exact mul_pos_of_neg_of_neg neg (by linarith)
  · rw [abs_of_pos pos] at lower
    exact mul_pos pos (by linarith)

end SparseLienard.R48Fold

