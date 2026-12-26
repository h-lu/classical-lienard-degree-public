module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.MovingCrest
public import SparseLienard.ScaledInwardStrip
public import SparseLienard.R48FoldRelativeGap

public section

/-! The scaled inward-strip estimate is applied to the actual classical
crest, with its own divided degree and two controls. -/
noncomputable section
namespace ClassicalLienard.Cap
open Set Filter Polynomial SparseLienard
open scoped Topology
attribute [local irreducible] field lowerHit turnPotential
set_option maxHeartbeats 650000

/-- At physical radius R the inward branch of every bounded-height
marked turn loses arbitrarily little ordinate at large R. -/
theorem uniform_inward_strip {P : ℝ[X]} {m j : ℕ} (zero : P.eval 0=0) (degree : P.natDegree=m)
    (cp : 0<P.leadingCoeff) (even : Even m) (gm : 2 < m) (jm : j < m) (b M A σ : ℝ)
    (side : σ=1 ∨ σ= -1) {H η : ℝ} (D : DescendingCuts (crest m P.leadingCoeff) H) (tol : 0<η) :
    ∀ᶠ R : ℝ in atTop, ∀ w∈Icc (-M) M ×ˢ Icc (-M) M, ∀ z∈Ioo D.left D.right,
      let W := exterior P m j P.leadingCoeff b R w.1 w.2
      ∀ S : DescendingMark W 1 σ (R^m*H) (R*z), |S.flight.path S.time 1|≤A →
        ∃ y : ℝ → ℝ, InwardGraphOn (fun x => W.eval (σ*x)) 1 (Icc 0 R) y ∧ y 0=S.lower ∧
          (∀ t∈Icc S.time S.flight.time, σ*S.flight.path t 0≤R → y (σ*S.flight.path t 0)=S.flight.path t 1) ∧
          0≤S.flight.path S.time 1-y R ∧ S.flight.path S.time 1-y R<η := by
  let γ := (1+D.left)/2
  have first : 1<γ := by dsimp [γ]; linarith only [D.beyond]
  have inner : γ<D.left := by dsimp [γ]; linarith only [D.beyond]
  let V := crest m P.leadingCoeff D.left/4
  have vp : 0<V := div_pos D.left_pos (by norm_num)
  let sm := radialChart_smooth P m j b σ
  obtain ⟨N,np,fall⟩ := sm.derivPoly.uniform_falling (E := (crestPolynomial m P.leadingCoeff).derivative)
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (-M) M ×ˢ Icc (-M) M)) (fun w => by rw [radialChart_zero degree jm even b σ side]) (inner.trans D.interval).le (fun x hx => by
      rw [crestPolynomial_first (by omega)]
      have one := first.trans_le hx.1
      have mp : 0<(m:ℝ) := by exact_mod_cast (show 0 < m by omega)
      have xp := zero_lt_one.trans one
      exact mul_neg_of_pos_of_neg xp (mul_neg_of_pos_of_neg (mul_pos (mul_pos mp cp) (pow_pos xp _))
        (sub_neg.mpr (one_lt_pow₀ one (by decide)))))
  have level : Tendsto (fun R : ℝ => A/R^m) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))
  have layer : Tendsto (fun R : ℝ => 1/R^m) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))
  filter_upwards [tendsto_inv_atTop_zero.eventually fall,chart_uniform degree jm even b M D.cut vp,
    layer.eventually_lt_const (sub_pos.mpr inner),level.eventually_lt_const vp,
    (inwardStripCost_tendsto (by omega : 2 < m) γ D.right V N).eventually_lt_const tol,
    eventually_gt_atTop (1:ℝ)] with R falling close gap small tiny big
  intro w hw z hz
  dsimp only
  intro S hs
  let W := exterior P m j P.leadingCoeff b R w.1 w.2
  let F := chart P m j b R⁻¹ w
  let Q := radialChart P m j b σ R⁻¹ w
  have rp := zero_lt_one.trans big
  have dp := pow_pos rp m
  have coord (x : ℝ) : Q.eval x=F.eval (σ*x) := by
    exact radialChart_eval .. 
  have scaled (x : ℝ) : W.eval (σ*(R*x))=R^m*Q.eval x := by
    rw [coord,mul_left_comm σ R x]
    exact (chart_scale degree jm rp b (σ*x) w).symm
  have turn := S.turning.trans (scaled z)
  have top : Q.eval z<V := by
    have le := (le_abs_self _).trans hs
    rw [turn,mul_comm] at le
    exact ((le_div_iff₀ dp).mpr le).trans_lt small
  have floor (x : ℝ) (hx : x∈Icc 1 γ) : V≤Q.eval x-Q.eval z := by
    have xc := hx.2.trans (((inner.trans D.interval).trans D.separated).trans D.finite).le
    have obs := (abs_lt.mp (close w hw σ side x ⟨zero_le_one.trans hx.1,xc⟩)).1
    have val := (crest_geometry (m:=m) (by omega) cp).2.1.antitoneOn (show x∈Ici 1 from hx.1)
      (show D.left∈Ici 1 from D.beyond.le) (hx.2.trans inner.le)
    rw [coord]
    change -(crest m P.leadingCoeff D.left/4)<F.eval (σ*x)-crest m P.leadingCoeff x at obs
    dsimp only [V] at top ⊢
    linarith only [obs,val,top,D.left_pos]
  have room := gap.le.trans ((show D.left-γ≤z-γ by linarith only [hz.1]).trans
    (le_mul_of_one_le_left (sub_nonneg.mpr (inner.trans hz.1).le) big.le))
  have unit : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
  obtain ⟨y,G,axis,physical,nn,loss⟩ := S.scaled_inward_strip unit
    (by simpa [W] using zero) big.le (by omega : 2 ≤ m)
    first.le (inner.trans hz.1) hz.2.le vp np room scaled floor
    (fun x hx => falling w hw x ⟨hx.1,hx.2.trans hz.2.le⟩)
  exact ⟨y,G,axis,physical,nn,loss.trans_lt tiny⟩

end ClassicalLienard.Cap
