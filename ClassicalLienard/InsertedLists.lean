module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.RetainedStability

@[expose] public section

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard
open scoped Topology

/-- This radius always denotes the innermost positive crossing. -/
def firstEntry (Q : ℝ[X]) (Y : ℝ) := sInf {x : ℝ | 0<x ∧ Q.eval x=Y}

theorem FirstCrossing.firstEntry_eq {Q : ℝ[X]} {Y r : ℝ} (F : FirstCrossing Q 1 Y r) :
    firstEntry Q Y=r := by
  have hit : Q.eval r=Y := by simpa using F.hit
  have least : IsLeast {x : ℝ | 0<x ∧ Q.eval x=Y} r := by
    refine ⟨⟨F.radius,hit⟩,?_⟩
    intro x hx
    by_contra! before
    have h := F.before x ⟨hx.1.le,before⟩
    rw [one_mul,hx.2] at h
    exact h.false
  exact least.csInf_eq

def upperCostAt (Q g : ℝ[X]) (Y : ℝ) := upperCost Q g (firstEntry Q Y)

namespace Well

theorem insert_cost_limits {P g : ℝ[X]} {m : ℕ} (degree : P.natDegree=m) (hm : 2 < m)
    (lead : 0<P.leadingCoeff) (zero : P.eval 0=0) {a s Y : ℝ} (ap : 0<a) (small : a<2)
    (side : s=a ∨ s= -a) (yp : 0<Y) (cross : ∃ x, FirstCrossing P 1 Y x) :
    let Q := fun R => insert P m P.leadingCoeff s R
    let G := fun R : ℝ => insertionWeight g m P.leadingCoeff s R⁻¹
    (∀ᶠ R in atTop, FirstCrossing (Q R) 1 Y (firstEntry (Q R) Y)) ∧
      Tendsto (fun R => upperCostAt (Q R) (G R) Y) atTop (𝓝 (upperCostAt P g Y)) ∧
      Tendsto (fun R => incomingCost (Q R) (G R) Y) atTop (𝓝 (incomingCost P g Y)) := by
  intro Q G
  obtain ⟨x,F⟩ := cross
  obtain ⟨r,_,ar,upper,inc⟩ := insert_old_positive (g:=g) degree hm lead zero ap small side yp F
  refine ⟨ar.mono (fun R h => h.firstEntry_eq.symm ▸ h),?_,inc⟩
  rw [upperCostAt,F.firstEntry_eq]
  exact upper.congr' (ar.mono fun R h => by change upperCost (Q R) (G R) (r R)=upperCost (Q R) (G R) (firstEntry (Q R) Y); rw [h.firstEntry_eq])

/-- One insertion radius works for every old upper and incoming sign.
The switch chooses the manuscript's reversed orientation for incoming
comparisons. Heights can be repeated in different tests. -/
theorem insert_old_positive_list {P M g k : ℝ[X]} {m n : ℕ} (pd : P.natDegree=m) (md : M.natDegree=m)
    (hm : 2 < m) (lead : 0<P.leadingCoeff) (same : M.leadingCoeff=P.leadingCoeff)
    (pz : P.eval 0=0) (mz : M.eval 0=0) {a s : ℝ} (ap : 0<a) (small : a<2) (side : s=a ∨ s= -a)
    (Y sign : Fin n → ℝ) (incoming : Fin n → Bool) (positive : ∀ i, 0<Y i)
    (crossP : ∀ i, ∃ r, FirstCrossing P 1 (Y i) r) (crossM : ∀ i, ∃ r, FirstCrossing M 1 (Y i) r)
    (strict : ∀ i, 0<sign i*(if incoming i then incomingCost M k (Y i)-incomingCost P g (Y i)
      else upperCostAt P g (Y i)-upperCostAt M k (Y i))) :
    ∀ᶠ R : ℝ in atTop, let c := P.leadingCoeff
      let U := insert P m c s R
      let V := insert M m c (-s) R
      let u := insertionWeight g m c s R⁻¹
      let v := insertionWeight k m c (-s) R⁻¹
      ∀ i, FirstCrossing U 1 (Y i) (firstEntry U (Y i)) ∧ FirstCrossing V 1 (Y i) (firstEntry V (Y i)) ∧
        0<sign i*(if incoming i then incomingCost V v (Y i)-incomingCost U u (Y i)
          else upperCostAt U u (Y i)-upperCostAt V v (Y i)) := by
  have other : -s=a ∨ -s= -a := by rcases side with e|e <;> simp [e]
  dsimp only
  apply eventually_all.mpr
  intro i
  have plus := insert_cost_limits (g:=g) pd hm lead pz ap small side (positive i) (crossP i)
  have minus := insert_cost_limits (g:=k) md hm (same ▸ lead) mz ap small other (positive i) (crossM i)
  rw [same] at minus
  have old := strict i
  by_cases flag : incoming i=true
  · simp only [flag,ite_true] at old ⊢
    exact plus.1.and (minus.1.and (((minus.2.2.sub plus.2.2).const_mul (sign i)).eventually_const_lt old))
  · simp only [flag] at old ⊢
    exact plus.1.and (minus.1.and (((plus.2.1.sub minus.2.1).const_mul (sign i)).eventually_const_lt old))

end Well
end ClassicalLienard

