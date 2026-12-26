module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.OneValleyVariation

@[expose] public section

/-! Addition of the last valley's three arc terms in the subfloor, middle
and supercrest bands. The same completed-arc offset enters both sectors. -/
noncomputable section
namespace SparseLienard
open Set Polynomial Filter
open scoped Topology

def lastValleyValues (h m M offset rise band floorU : ℝ) : ℝ × ℝ :=
  if h < m then (offset+rise,offset+rise)
  else if h<M then (offset+band,offset+band+rise-floorU)
  else (offset+band-floorU+rise,offset+band-floorU+rise)

theorem OneValley.last_values {E g Q : ℝ[X]} {p c a h v : ℝ} (shape : OneValley E.eval p c)
    (aa : a∈Icc 0 p) (landing : E.eval a=E.eval c) (hit : E.eval v=h)
    (low : h<E.eval c → v∈Icc 0 p) (high : ¬h<E.eval c → c≤v) :
    lastValleyValues h (E.eval c) (E.eval p) 0 (radialVariation g Q v)
      (radialVariation g Q a+g.eval a*Q.eval c) (radialVariation g Q c) = oneValleyVariations E g Q p c h := by
  by_cases l : h<E.eval c
  · have inv := hit ▸ branchInverse_at shape.firstRise.injOn (low l)
    simp only [lastValleyValues,oneValleyVariations,l,ite_true,zero_add,inv]
  · have a' := landing ▸ branchInverse_at shape.firstRise.injOn aa
    have v' := hit ▸ branchInverse_at shape.lastRise.injOn (high l)
    simp only [lastValleyValues,oneValleyVariations,l,ite_false,zero_add,a',v']

/-- All chamber decisions persist away from critical heights. This applies
to the normalized terms even when the leading odd coefficient is negative. -/
theorem lastValleyValues_limit {ι : Type*} {l : Filter ι} {m M o u b c : ι → ℝ}
    {h m₀ M₀ o₀ u₀ b₀ c₀ : ℝ} (hm : h≠m₀) (hM : h≠M₀)
    (ml : Tendsto m l (𝓝 m₀)) (Ml : Tendsto M l (𝓝 M₀)) (ol : Tendsto o l (𝓝 o₀))
    (ul : Tendsto u l (𝓝 u₀)) (bl : Tendsto b l (𝓝 b₀)) (cl : Tendsto c l (𝓝 c₀)) :
    Tendsto (fun i => lastValleyValues h (m i) (M i) (o i) (u i) (b i) (c i)) l
      (𝓝 (lastValleyValues h m₀ M₀ o₀ u₀ b₀ c₀)) := by
  rcases lt_or_gt_of_ne hm with small|large
  · simp only [lastValleyValues,small,ite_true]
    apply ((ol.add ul).prodMk_nhds (ol.add ul)).congr'
    filter_upwards [ml.eventually_const_lt small] with i hi
    simp [hi]
  · have full := ml.eventually_lt_const large
    rcases lt_or_gt_of_ne hM with mid|out
    · simp only [lastValleyValues,not_lt.mpr large.le,ite_false,mid,ite_true]
      apply ((ol.add bl).prodMk_nhds (((ol.add bl).add ul).sub cl)).congr'
      filter_upwards [full,Ml.eventually_const_lt mid] with i hi hj
      simp [not_lt.mpr hi.le,hj]
    · simp only [lastValleyValues,not_lt.mpr large.le,not_lt.mpr out.le,ite_false]
      have sum := (((ol.add bl).sub cl).add ul)
      apply (sum.prodMk_nhds sum).congr'
      filter_upwards [full,Ml.eventually_lt_const out] with i hi hj
      simp [not_lt.mpr hi.le,not_lt.mpr hj.le]

theorem lastValleyValues_mul (h m M k o u b c : ℝ) :
    lastValleyValues h m M (k*o) (k*u) (k*b) (k*c)=
    (k*(lastValleyValues h m M o u b c).1,k*(lastValleyValues h m M o u b c).2) := by
  by_cases low : h < m <;> by_cases mid : h<M <;> simp [lastValleyValues,low,mid,mul_add,mul_sub]

end SparseLienard
