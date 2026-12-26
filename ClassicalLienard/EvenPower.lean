module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.MonomialTests
public import ClassicalLienard.StageTransfer
import all ClassicalLienard.SeedWindows

@[expose] public section

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard
open scoped Topology
open private strict_snoc from ClassicalLienard.SeedWindows

theorem PositiveMarks.even_power {P M : ℝ[X]} {m k n : ℕ} (pd : P.natDegree=m) (md : M.natDegree=m)
    (mp : 0 < m) (kp : 0<k) (cp : 0<P.leadingCoeff) (cm : 0<M.leadingCoeff) (zp : P.eval 0=0) (zm : M.eval 0=0)
    {Y : Fin n → ℝ} {s : Bool} (old : PositiveMarks P M s Y) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), PositiveMarks (addPower P k u) (addPower M k u) s Y := by
  have lim : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have kind : ∀ᶠ u in 𝓝[>] (0:ℝ), 0≤u ∨ k ≤ m := (show ∀ᶠ u in 𝓝[>] (0:ℝ), 0<u from self_mem_nhdsWithin).mono fun _ hv => Or.inl hv.le
  have each (i : Fin n) := by
    obtain ⟨_,p,pu,pi⟩ := power_positive_at_crossing pd mp kp cp zp lim kind (old.positive i) (old.right i)
    obtain ⟨_,n,nu,ni⟩ := power_positive_at_crossing md mp kp cm zm lim kind (old.positive i) (old.left i)
    have rate : Tendsto (fun u => positiveCost s (addPower P k u) (Y i)-positiveCost s (addPower M k u) (Y i))
        (𝓝[>] (0:ℝ)) (𝓝 (positiveCost s P (Y i)-positiveCost s M (Y i))) := by
      cases s
      · exact pu.sub nu
      · exact pi.sub ni
    exact p.and (n.and ((rate.const_mul ((-1:ℝ)^i.val)).eventually_const_lt (old.signs i)))
  filter_upwards [eventually_all.mpr each] with u rows
  exact ⟨old.increasing,old.positive,fun i => (rows i).1,fun i => (rows i).2.1,fun i => (rows i).2.2⟩

theorem NegativeMarks.even_power {P M : ℝ[X]} {m k n : ℕ} (pd : P.natDegree=m) (md : M.natDegree=m)
    (mp : 2 < m) (cp : 0<P.leadingCoeff) (cm : 0<M.leadingCoeff) (pf : ∀ x≥0, 0≤P.eval x) (mf : ∀ x≥0, 0≤M.eval x)
    {Y : Fin n → ℝ} (old : NegativeMarks P M Y) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), NegativeMarks (addPower P k u) (addPower M k u) Y := by
  have lim : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have kind : ∀ᶠ u in 𝓝[>] (0:ℝ), 0≤u ∨ k ≤ m := (show ∀ᶠ u in 𝓝[>] (0:ℝ), 0<u from self_mem_nhdsWithin).mono fun _ hv => Or.inl hv.le
  have each (i : Fin n) := ((power_negative_test pd mp cp pf lim kind (old.positive i)).sub
    (power_negative_test md mp cm mf lim kind (old.positive i))).const_mul (-((-1:ℝ)^i.val))
  filter_upwards [eventually_all.mpr (fun i => (each i).eventually_const_lt (old.signs i))] with u rows
  exact ⟨old.increasing,old.positive,rows⟩

theorem PositiveMarks.add_far {P M : ℝ[X]} {n : ℕ} {s : Bool} {Y : Fin n → ℝ}
    (old : PositiveMarks P M s Y) {H : ℝ} (later : ∀ i, Y i<H) (hp : 0<H)
    (p : FirstCrossing P 1 H (firstEntry P H)) (m : FirstCrossing M 1 H (firstEntry M H))
    (sign : 0<(-1:ℝ)^n*(positiveCost s P H-positiveCost s M H)) :
    PositiveMarks P M s (Fin.snoc (α:=fun _ => ℝ) Y H) where
  increasing := strict_snoc old.increasing later
  positive i := Fin.lastCases (by simpa only [Fin.snoc_last] using hp) (fun j => by simpa only [Fin.snoc_castSucc] using old.positive j) i
  right i := Fin.lastCases (by simpa only [Fin.snoc_last] using p) (fun j => by simpa only [Fin.snoc_castSucc] using old.right j) i
  left i := Fin.lastCases (by simpa only [Fin.snoc_last] using m) (fun j => by simpa only [Fin.snoc_castSucc] using old.left j) i
  signs i := Fin.lastCases (by simpa only [Fin.snoc_last,Fin.val_last] using sign)
    (fun j => by simpa only [Fin.snoc_castSucc,Fin.val_castSucc] using old.signs j) i

theorem addPower_degree {P : ℝ[X]} {k : ℕ} (above : P.natDegree<k) {u : ℝ} (up : 0<u) :
    (addPower P k u).natDegree=k ∧ (addPower P k u).leadingCoeff=u := by
  have d := natDegree_monomial_eq k up.ne'
  have deg : (addPower P k u).natDegree=k := by rw [addPower,C_mul_X_pow_eq_monomial,natDegree_add_eq_right_of_natDegree_lt (above.trans_eq d.symm),d]
  refine ⟨deg,?_⟩
  change (addPower P k u).coeff (addPower P k u).natDegree=u
  rw [deg,addPower,C_mul_X_pow_eq_monomial,coeff_add,coeff_eq_zero_of_natDegree_lt above,coeff_monomial_same,zero_add]

def CoreGerm.add_even_power {P : ℝ[X]} {η : ℝ} (G : CoreGerm P η) {k : ℕ} (kp : 1<k) (u : ℝ) :
    CoreGerm (addPower P (2*k) u) η where
  evenPart := addPower G.evenPart k u
  oddFactor := G.oddFactor
  axis := by simp [G.axis,zero_pow (by omega : k≠0)]
  slope := by simp [addPower,derivative_add,derivative_pow,zero_pow (by omega : k-1≠0),G.slope]
  cubic := G.cubic
  sides s side x hx := by
    rw [addPower_eval,G.sides s side x hx,addPower_eval,pow_mul]
    have val : (s*x)^2=x^2 := by rcases side with rfl|rfl <;> simp
    rw [val]; ring

end ClassicalLienard

