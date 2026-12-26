module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.UniformPaired
public import ClassicalLienard.OddVariation
public import ClassicalLienard.UniformAbsolute
public import ClassicalLienard.LevelSlope

public section

noncomputable section
namespace ClassicalLienard.Cap
open Set Filter Polynomial SparseLienard
open scoped Topology
attribute [local irreducible] field lowerHit turnPotential turnRadius chart radialChart jetPolynomial crestPolynomial
set_option maxHeartbeats 900000

/-- First variation of the actual pair of moving radial energies, on
either exponent gap. Both landing levels may move independently. -/
theorem cap_energy_difference {P : ℝ[X]} {m j : ℕ} (degree : P.natDegree=m) (gm : 2 < m) (jm : j < m)
    (jp : 1<j) (even : Even m) (jo : Odd j) (cp : 0<P.leadingCoeff) (nz : P.coeff j≠0)
    (high : ∀ i, j < i → Odd i → P.coeff i=0) (M : ℝ) {H Y u : ℝ} (D : DescendingCuts (crest m P.leadingCoeff) H)
    (up : 1<u) (target : crest m P.leadingCoeff u=Y) {err : ℝ → ℝ} (flat : Tendsto err atTop (𝓝 0)) {η : ℝ} (ep : 0<η) :
    ∀ᶠ R : ℝ in atTop, ∀ w∈Icc (-M) M ×ˢ Icc (-M) M,
      let F := fun σ => radialChart P m j (P.coeff j) σ R⁻¹ w
      let scale := 2/R^(m-j)
      ∀ (G : RegularCrest (F 1) D.left D.cut) (B : RegularCrest (F (-1)) D.left D.cut),
      ∀ x∈Icc D.left D.cut, ∀ y∈Icc D.left D.cut,
        |((F 1).eval x-Y)/scale|≤err R → |((F (-1)).eval y-Y)/scale|≤err R →
        |(slopeEnergy (F 1) G.radius x-slopeEnergy (F (-1)) B.radius y)/scale-jetVariation P m j u w|<η := by
  let E := crestPolynomial m P.leadingCoeff
  let b := P.coeff j
  let F := fun p : ℝ×(ℝ×ℝ) => radialChart P m j b (-1) p.1 p.2
  let J := fun p : ℝ×(ℝ×ℝ) => jetPolynomial P j b p.1 p.2
  let t := fun R : ℝ => 2/R^(m-j)
  have two : 2 ≤ m := by omega
  have pn := (fall_at_zero two cp up).ne'
  have reg : E.derivative.eval u≠0 := by intro z; rw [z,neg_zero,zero_div] at pn; exact pn rfl
  have simple : E.derivative.derivative.eval 1≠0 := by
    dsimp only [E]; rw [crestPolynomial_bend two]
    have mp : 0<(m:ℝ) := by exact_mod_cast (by omega : 0 < m)
    positivity
  have crestZero : E.derivative.divX.eval 1=0 := by rw [crestSlope_eval two one_ne_zero]; simp [slope]
  have peak (x : ℝ) (hx : x∈Icc 0 D.cut) (ne : x≠1) : E.eval x<E.eval 1 := by
    simpa only [E,crestPolynomial_eval] using crest_strict two cp hx.1 ne
  have unique (x : ℝ) (hx : x∈Icc D.left D.cut) (hit : E.eval x=Y) : x=u := by
    rw [show E.eval x=crest m P.leadingCoeff x from crestPolynomial_eval ..] at hit
    exact (crest_geometry two cp).2.1.injOn (D.beyond.le.trans hx.1) up.le (hit.trans target.symm)
  have large : Tendsto t atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))
  have nonzero : ∀ᶠ R in atTop, t R≠0 := (eventually_gt_atTop (0:ℝ)).mono (fun R rp => (div_pos (by norm_num) (pow_pos rp (m-j))).ne')
  have estimate := uniform_paired_action (F:=F) (J:=J) (τ:=fun R : ℝ => R⁻¹) (t:=t) (K:=Icc (-M) M ×ˢ Icc (-M) M)
    (isCompact_Icc.prod isCompact_Icc) (radialChart_smooth P m j b (-1)) (jetPolynomial_smooth P j b)
    (radialChart_zero degree jm even b (-1) (.inr rfl)) peak crestZero simple reg unique (crest_divided two _)
    (fun w _ => jet_slope jp jo nz high w) tendsto_inv_atTop_zero large nonzero flat ep
  filter_upwards [estimate,eventually_gt_atTop (0:ℝ)] with R rates rp w hw
  dsimp only
  intro G B x hx y hy hp hn
  have val := rates w hw
  dsimp only [F,J,t,b] at val
  rw [← chart_pair degree jm even jo (by omega) nz high rp w] at val
  have dc := (D.interval.trans D.separated).trans D.finite
  have one : (1:ℝ)∈Icc 0 D.cut := ⟨zero_le_one,(D.beyond.trans dc).le⟩
  exact val G.radius ⟨G.pos.le,(G.before.trans dc).le⟩ B.radius ⟨B.pos.le,(B.before.trans dc).le⟩
    x hx y hy (G.maximum _ one) (B.maximum _ one) G.critical B.critical hp hn

/-- Absolute coarse comparison of ordinary gaps of two actual marked
flights, at any common limiting regular landing level. -/
theorem cap_log_difference {P : ℝ[X]} {m j : ℕ} (degree : P.natDegree=m) (gm : 2 < m) (jm : j < m)
    (jp : 1<j) (even : Even m) (jo : Odd j) (cp : 0<P.leadingCoeff) (nz : P.coeff j≠0)
    (high : ∀ i, j < i → Odd i → P.coeff i=0) (zero : P.eval 0=0) (focus : |P.derivative.eval 0|<2)
    (M : ℝ) {H Y u : ℝ} (hp : 0<H) (D : DescendingCuts (crest m P.leadingCoeff) H)
    (up : 1<u) (target : crest m P.leadingCoeff u=Y) {err : ℝ → ℝ} (flat : Tendsto err atTop (𝓝 0)) {η : ℝ} (ep : 0<η) :
    ∀ᶠ R : ℝ in atTop, ∀ w∈Icc (-M) M ×ˢ Icc (-M) M,
      let F := chart P m j (P.coeff j) R⁻¹ w
      let ε := (R/R^m)^2
      let scale := 2/R^(m-j)
      ∀ x∈Icc D.left D.cut, ∀ y∈Icc D.left D.cut,
      ∀ (S : DescendingMark F ε 1 H x) (T : DescendingMark F ε (-1) H y),
        |(S.flight.path S.time 1-Y)/scale|≤err R → |(T.flight.path T.time 1-Y)/scale|≤err R →
        D.buffer≤turnRadius F ε 1 S.reference → turnRadius F ε 1 S.reference≤D.cut →
        D.buffer≤turnRadius F ε (-1) T.reference → turnRadius F ε (-1) T.reference≤D.cut →
        ε≤turnPotential F ε 1 S.reference-turnPotential F ε 1 S.upper →
        ε≤turnPotential F ε (-1) T.reference-turnPotential F ε (-1) T.upper →
        |(-ε/scale)*Real.log ((S.reference-S.upper)/(T.reference-T.upper))-jetVariation P m j u w|<η := by
  let b := P.coeff j
  have tol : 0<η/2 := half_pos ep
  have absRate {σ : ℝ} (s : σ=1 ∨ σ= -1) := uniform_absolute_action degree gm jm jp even cp zero focus b M σ s hp D tol
  have crests {σ : ℝ} (s : σ=1 ∨ σ= -1) := regular_chart_crest degree (by omega) jm even cp b M σ s D
  filter_upwards [absRate (.inl rfl),absRate (.inr rfl),crests (.inl rfl),crests (.inr rfl),
    cap_energy_difference degree gm jm jp even jo cp nz high M D up target flat tol,eventually_gt_atTop (0:ℝ)] with R pos neg cpos cneg comp rp
  intro w hw F ε scale x hx y hy S T levS levT bS cS bT cT gapS gapT
  let G := (cpos w hw).some
  let B := (cneg w hw).some
  let Q := fun σ => radialChart P m j b σ R⁻¹ w
  let I := slopeEnergy (Q 1) G.radius x
  let J := slopeEnergy (Q (-1)) B.radius y
  let V := jetVariation P m j u w
  have valS : (Q 1).eval x=S.flight.path S.time 1 := (radialChart_eval P m j b 1 R⁻¹ x w).trans S.turning.symm
  have valT : (Q (-1)).eval y=T.flight.path T.time 1 := (radialChart_eval P m j b (-1) R⁻¹ y w).trans T.turning.symm
  have diff := comp w hw G B x hx y hy (valS ▸ levS) (valT ▸ levT)
  have wgt : 0<R^(m-j) := pow_pos rp _
  have inv : 1/scale=R^(m-j)/2 := by dsimp only [scale]; field_simp
  let a := Real.log (S.reference-S.upper)
  let c := Real.log (T.reference-T.upper)
  have errs := pos w hw G x hx S bS cS gapS
  have errt := neg w hw B y hy T bT cT gapT
  change R^(m-j)*|-ε*a-I|<η/2 at errs
  change R^(m-j)*|-ε*c-J|<η/2 at errt
  change |(I-J)/scale-V|<η/2 at diff
  rw [show (I-J)/scale=(R^(m-j)/2)*(I-J) by rw [← inv]; ring] at diff
  rw [Real.log_div (sub_pos.mpr S.upper_lt).ne' (sub_pos.mpr T.upper_lt).ne']
  change |(-ε/scale)*(a-c)-V|<η
  rw [show -ε/scale= -(R^(m-j)/2)*ε by rw [← inv]; ring]
  rw [← abs_of_pos wgt,← abs_mul] at errs errt
  apply abs_lt.mpr
  constructor <;> linarith only [(abs_lt.mp errs).1,(abs_lt.mp errs).2,(abs_lt.mp errt).1,(abs_lt.mp errt).2,(abs_lt.mp diff).1,(abs_lt.mp diff).2]

end ClassicalLienard.Cap

