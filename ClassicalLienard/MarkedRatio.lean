module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.AnnularSlope

public section

noncomputable section
namespace ClassicalLienard.Cap
open Set Filter Polynomial SparseLienard MeasureTheory
open scoped Topology

/-- Logarithmic gap ratio for two actual descending marks on one side
of a field with arbitrary linear term. Only annular slopes are bounded. -/
theorem marked_ratio {P Q : ℝ[X]} {ε σ H z z₀ l r B C M V N low top δ : ℝ}
    (S : DescendingMark P ε σ H z) (D : DescendingMark P ε σ H z₀)
    (ep : 0<ε) (unit : σ*σ=1) (zero : P.eval 0=0) (rad : ∀ x, Q.eval x=P.eval (σ*x))
    (one : 1<l) (hz : z∈Icc l r) (hz₀ : z₀∈Icc l r) (rb : r<B)
    (past : B≤turnRadius P ε σ S.reference) (stop : turnRadius P ε σ S.reference≤C)
    (room : ε≤(B^2-r^2)/2) (mp : 0≤M) (vp : 0≤V) (np : 0<N)
    (bound : ∀ x∈Icc (1/2) C, |Q.derivative.eval x|≤M)
    (curv : ∀ x∈Icc (1/2) C, |Q.derivative.derivative.eval x|≤V)
    (desc : ∀ x∈Icc l C, N≤ -Q.derivative.eval x)
    (lp : 0<low) (crest : low≤Q.eval 1) (cap : S.reference≤top) (dp : 0<δ)
    (axis : ∀ x∈Icc 0 (1/2), Q.eval x+δ≤Q.eval 1) :
    |Real.log ((S.reference-S.upper)/(D.reference-D.upper))+
      (∫ u in z₀^2/2..z^2/2, (potentialFall Q u)^2)/ε| ≤
      ratioError (M/(1/2)) (N/C) (V/(1/2)^2+M/(1/2)^3) ((r^2-l^2)/2) low top +
        Real.log (top/low)+ε/δ^2*((1/2)^2/2) := by
  let φ := fun u => Q.eval (potentialRadius u)
  let T := turnPotential P ε σ
  have pos := zero_lt_one.trans one
  have rp := pos.trans_le (hz.1.trans hz.2)
  have cp := (rp.trans rb).trans_le (past.trans stop)
  have ref : D.reference=S.reference := D.reference_eq.trans S.reference_eq.symm
  have lower {x : ℝ} (hx : x∈Icc l r) : x^2/2∈Icc (l^2/2) (r^2/2) :=
    ⟨by linarith only [pow_le_pow_left₀ pos.le hx.1 2],by linarith only [pow_le_pow_left₀ (pos.le.trans hx.1) hx.2 2]⟩
  have tr {x : ℝ} (F : DescendingMark P ε σ H x) : turnPotential P ε σ F.upper=x^2/2 := by
    have val := F.flight.turnRadius_sq ep zero; rw [F.radius] at val; linarith only [val]
  have refSq := S.refFlight.turnRadius_sq ep zero
  have geom : ε≤T S.reference-r^2/2 := by
    dsimp only [T]; linarith only [room,refSq,pow_le_pow_left₀ (rp.le.trans rb.le) past 2]
  have ap : (1/2:ℝ)<l^2/2 := by
    linarith only [one_lt_pow₀ one (by decide : (2:ℕ)≠0)]
  have reg := annular_control (q:=Q) (d:=1/2) (by norm_num) (by linarith only [one] : (1/2:ℝ)≤l)
    (by simpa only [potentialRadius,turnRadius] using stop : potentialRadius (T S.reference)≤C) np.le mp vp bound curv desc
  have crest1 : φ (1/2)=Q.eval 1 := by
    dsimp only [φ,potentialRadius]; norm_num
  have gap (u : ℝ) (hu : u∈Icc 0 ((1/2)^2/2)) : φ u+δ≤φ (1/2) := by
    rw [crest1]; exact axis _ ⟨Real.sqrt_nonneg _,(potentialRadius_mono hu.2).trans_eq (potentialRadius_sq_div_two (by norm_num : (0:ℝ)≤1/2))⟩
  have yes := halfFlight_annular_log_gap S.refFlight S.flight D.flight ep unit zero
    (φ:=φ) (fun x hx => by dsimp only [φ]; rw [potentialRadius_sq_div_two hx,rad])
    (Q.continuous.comp potentialRadius_continuous).continuousOn (by norm_num) (by norm_num) ap reg geom
    (div_nonneg mp (by norm_num)) (div_pos np cp) (by positivity)
    (by linarith : r^2/2-l^2/2≤(r^2-l^2)/2) (tr S ▸ lower hz) (tr D ▸ lower hz₀)
    lp (crest1 ▸ crest) cap dp gap
  rw [ref]
  simpa only [tr S,tr D] using yes

end ClassicalLienard.Cap
