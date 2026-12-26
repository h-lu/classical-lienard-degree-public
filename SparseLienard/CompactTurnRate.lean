module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.OrdinaryActionCut
public import SparseLienard.DeficitIntegral
public import SparseLienard.FiniteLaplace

public section

/-! A finite Laplace estimate on a compact strip of physical flights.
Only the common radial cut enters the bound. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial MeasureTheory
open scoped Topology NNReal

theorem compact_inward_log_rate {P g : ℝ[X]} {ε σ h β R : ℝ}
    (zero : P.eval 0=0) (he : 0<ε) (unit : σ*σ=1)
    (hb : h<β) (rp : 0≤R)
    (flights : ∀ x∈Icc h β, Nonempty (HalfFlight (field P ε) σ x (lowerHit (field P ε) σ x)))
    (slope : ∀ x, x*g.eval x=σ*P.derivative.eval (σ*x)) (L : ℝ≥0)
    (bound : ∀ x∈Icc 0 R, |g.eval x|≤L) (var : ∀ x∈Icc 0 R, |g.eval 0|+(∫ r in (0:ℝ)..x, |g.derivative.eval r|)≤L)
    (radius : turnPotential P ε σ β ≤ R^2/2) (length : ε ≤ turnPotential P ε σ β-turnPotential P ε σ h) :
    let F := turnPotential P ε σ
    let b := lowerHit (field P ε) σ
    let I := turnInwardAction (fun x => P.eval (σ*x)) g
    ∃ m∈Icc (F h) (F β), (∀ u∈Icc (F h) (F β), I m ≤ I u) ∧
      |-ε*Real.log (((b β)^2-(b h)^2)/(2*ε))-I m| ≤
        Real.sqrt ε*R*L+2*(L:ℝ)^2*ε+ε*(|Real.log ε|+Real.log (max 1 (R^2/2))) := by
  let q := fun x => P.eval (σ*x)
  let F := turnPotential P ε σ
  let b := lowerHit (field P ε) σ
  let I := turnInwardAction q g
  have nz : σ≠0 := fun z => by rw [z,zero_mul] at unit; exact zero_ne_one unit
  obtain ⟨ord,J,cont,phys,identity⟩ := squared_deficit_integral he nz zero hb flights
  have H := (flights h (left_mem_Icc.mpr hb.le)).some
  obtain ⟨τ,ht,tr,_⟩ := H.unique_turn zero he
  have start : 0≤F h := by dsimp only [F]; rw [H.turnPotential_eq he zero ht (sub_eq_zero.mp tr)]; positivity
  have sub : Icc (F h) (F β) ⊆ Icc 0 (R^2/2) := Icc_subset_Icc start radius
  have pc : ContDiff ℝ 1 P.eval := by simpa using Polynomial.contDiff_aeval (𝕜 := ℝ) P 1
  have reg : ContDiff ℝ 1 q := pc.comp (contDiff_const.mul contDiff_id)
  have dq (x : ℝ) : HasDerivAt q (x*g.eval x) x := by
    rw [slope]; convert! (P.hasDerivAt (σ*x)).comp x ((hasDerivAt_id x).const_mul σ) using 1; simp; ring
  have lip := (turnInwardAction_lipschitz g rp L reg dq bound var).mono sub
  obtain ⟨m,hm,least⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ord.le) lip.continuousOn
  have minI : ∀ u∈Icc (F h) (F β), I m ≤ I u := isMinOn_iff.mp least
  have approx (u : ℝ) (hu : u∈Icc (F h) (F β)) : |ε*J u-I u|≤Real.sqrt ε*R*L := by
    obtain ⟨x,_,G,s,hs,turn,pot,rate⟩ := phys u hu
    have rad := G.side s hs
    let r := σ*G.path s 0
    have sqr : r^2=2*u := by dsimp only [r]; rw [mul_pow,sq σ,unit,one_mul,← pot]; ring
    have er : Real.sqrt (2*u)=r := by rw [← sqr,Real.sqrt_sq rad.le]
    have rR : r≤R := (sq_le_sq₀ rad.le rp).mp (by linarith only [sqr,(sub hu).2])
    have actual := G.inward_action_error he unit zero hs turn slope
    change |ε*(∫ t in s..G.time, σ*P.derivative.eval (G.path t 0))-inwardAction q g r|≤_ at actual
    dsimp only [I,turnInwardAction]; rw [er,rate]
    apply actual.trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left rR (Real.sqrt_nonneg _)) (var r ⟨rad.le,rR⟩)
      (add_nonneg (abs_nonneg _) (intervalIntegral.integral_nonneg rad.le (fun _ _ => abs_nonneg _)))
      (mul_nonneg (Real.sqrt_nonneg _) rp)
  have lap := finite_laplace_sandwich_on_cut (m := I m) (δ := Real.sqrt ε*R*L) (K := 2*(L:ℝ)^2) (le_max_left 1 (R^2/2)) he length
    (show F β-F h ≤ max 1 (R^2/2) from (sub_le_self _ start).trans (radius.trans (le_max_right ..)))
    hm (by positivity) cont
    (fun t ht => by linarith only [(abs_le.mp (approx t ht)).1,minI t ht])
    (fun t ht near => by
      have dist := lip.dist_le_mul t ht m hm
      simp only [Real.dist_eq,NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_pow] at dist
      have step : I t-I m ≤ 2*(L:ℝ)^2*ε := (le_abs_self _).trans
        (dist.trans (mul_le_mul_of_nonneg_left near (by positivity)))
      linarith only [(abs_le.mp (approx t ht)).2,step])
  have integral : ((b β)^2-(b h)^2)/(2*ε)=∫ u in F h..F β, Real.exp (-J u) := by
    rw [← div_div,identity,mul_div_cancel_left₀ _ he.ne']
  exact ⟨m,hm,minI,integral.symm ▸ lap⟩

end SparseLienard
