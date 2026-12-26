module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.ValleySlope
public import SparseLienard.DeficitIntegral
public import SparseLienard.FiniteLaplace

public section

noncomputable section
namespace ClassicalLienard.Cap
open Set Polynomial SparseLienard MeasureTheory
open scoped Topology
attribute [local irreducible] field lowerHit turnPotential
set_option maxHeartbeats 750000

/-- A finite lower-return strip in the reflected field gives the absolute
rate of its squared endpoint deficit, including the linear divergence term.
The leading action starts at the actual trough and ends at the first turn. -/
theorem reflected_absolute_rate {P Q : ℝ[X]} {ε σ h H a r C d δ M Z : ℝ}
    (ep : 0<ε) (unit : σ*σ=1) (zero : P.eval 0=0)
    (rad : ∀ x, Q.eval x=P.eval (σ*x)) (order : h<H)
    (flights : ∀ y∈Icc h H, Nonempty (HalfFlight (field P ε) σ y (lowerHit (field P ε) σ y)))
    (top : ∀ y∈Icc h H, y-lowerHit (field P ε) σ y≤Z)
    (ap : 0≤a) (ar : a≤r) (low : ∀ x∈Icc 0 a, Q.eval a≤Q.eval x)
    (rise : MonotoneOn Q.eval (Icc a C)) (dp : 0<d) (past : 2*d<r) (gap : 0<δ)
    (trough : ∀ x∈Icc 0 d, Q.eval (2*d)+δ≤Q.eval x)
    (mp : 0≤M) (reg : ∀ x∈Icc 0 C, |Q.derivative.divX.eval x|≤M ∧
      |Q.derivative.divX.eval 0|+(∫ t in (0:ℝ)..x, |Q.derivative.divX.derivative.eval t|)≤M)
    (first : turnPotential P ε σ h=r^2/2) (cp : 0≤C)
    (last : turnPotential P ε σ H≤C^2/2) (long : ε≤turnPotential P ε σ H-turnPotential P ε σ h) :
    let g := Q.derivative.divX
    let hit := lowerHit (field P ε) σ
    |-ε*Real.log (((hit H)^2-(hit h)^2)/(2*ε))-slopeIntegral g g a r| ≤
      Real.sqrt ε*C*M+|Q.derivative.eval 0| *((Z/d+d*(ε/δ))+C*M)+M^2*ε+
        ε*(|Real.log ε|+Real.log (max 1 (C^2/2))) := by
  intro g hit
  let U := turnPotential P ε σ
  have nz : σ≠0 := by rintro rfl; norm_num at unit
  obtain ⟨wide,J,jc,actual,ident⟩ := squared_deficit_integral ep nz zero order flights
  let E := Real.sqrt ε*C*M+|Q.derivative.eval 0| *((Z/d+d*(ε/δ))+C*M)
  have rp := ap.trans ar
  have left : 0≤U h := (div_nonneg (sq_nonneg r) (by norm_num : (0:ℝ)≤2)).trans_eq first.symm
  have bounds (u : ℝ) (hu : u∈Icc (U h) (U H)) :
      let t := Real.sqrt (2*u)
      r≤t ∧ t≤C ∧ |ε*J u-slopeIntegral g g a t|≤E := by
    obtain ⟨y,hy,F,s,hs,turn,pot,eq⟩ := actual u hu
    let x := σ*F.path s 0
    have xp : 0<x := F.side s hs
    have sq : x^2=2*u := by dsimp only [x]; rw [mul_pow,sq σ,unit,one_mul,← pot]; ring
    have ix : r≤x := (sq_le_sq₀ rp xp.le).mp (by linarith only [sq,hu.1,first])
    have xc : x≤C := (sq_le_sq₀ xp.le cp).mp (by linarith only [sq,hu.2,last])
    have er : Real.sqrt (2*u)=x := by rw [← sq,Real.sqrt_sq xp.le]
    dsimp only; rw [er]; refine ⟨ix,xc,?_⟩
    have real := reflected_divergence_error F ep unit zero rad hs turn dp (past.trans_le ix) gap trough
    have variation := (reg x ⟨xp.le,xc⟩).2
    have vv : 0≤ |g.eval 0|+(∫ t in (0:ℝ)..x, |g.derivative.eval t|) :=
      add_nonneg (abs_nonneg _) (intervalIntegral.integral_nonneg xp.le (fun _ _ => abs_nonneg _))
    have regBound := mul_le_mul (mul_le_mul_of_nonneg_left xc (Real.sqrt_nonneg ε)) variation vv (mul_nonneg (Real.sqrt_nonneg _) cp)
    have slope := valley_action_error Q ap (ar.trans ix) xc low (rise.mono (Icc_subset_Icc_right xc)) mp (fun s ins => (reg s ins).1)
    have time := mul_le_mul_of_nonneg_left (add_le_add_right (div_le_div_of_nonneg_right (top y hy) dp.le) (d*(ε/δ))) (abs_nonneg (Q.derivative.eval 0))
    rw [eq]
    apply (abs_sub_le _ (inwardAction Q.eval g x) _).trans
    dsimp only [E]; linarith only [real,slope,time,regBound]
  let value := slopeIntegral g g a r
  have step (u : ℝ) (hu : u∈Icc (U h) (U H)) :
      0 ≤ slopeIntegral g g a (Real.sqrt (2*u))-value ∧
      slopeIntegral g g a (Real.sqrt (2*u))-value≤M^2*(u-U h) := by
    have b := bounds u hu
    have sq := Real.sq_sqrt (by linarith only [left,hu.1] : 0≤2*u)
    have inc := slope_increment (a:=a) g rp b.1 b.2.1 mp (fun x hx => (reg x hx).1)
    rw [sq,show 2*u/2=u by ring] at inc
    change _ ∧ _≤M^2*(u-turnPotential P ε σ h)
    rwa [first]
  have lap := finite_laplace_sandwich_on_cut (m:=value) (δ:=E) (K:=M^2) (le_max_left 1 (C^2/2)) ep long
    ((sub_le_self _ left).trans (last.trans (le_max_right ..))) (left_mem_Icc.mpr wide.le) (sq_nonneg M) jc
    (fun u hu => by linarith only [(abs_le.mp (bounds u hu).2.2).1,(step u hu).1])
    (fun u hu near => by
      have bounded := mul_le_mul_of_nonneg_left ((le_abs_self (u-U h)).trans near) (sq_nonneg M)
      linarith only [(abs_le.mp (bounds u hu).2.2).2,(step u hu).2,bounded])
  have convertVal : ((hit H)^2-(hit h)^2)/(2*ε)=∫ u in U h..U H, Real.exp (-J u) := by
    rw [← div_div,ident,mul_div_cancel_left₀ _ ep.ne']
  rw [convertVal]; exact lap

end ClassicalLienard.Cap

