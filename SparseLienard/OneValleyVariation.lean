module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.OneValleyGeometry
public import SparseLienard.RadialVariation

@[expose] public section

/-! Evaluation of the ordinary and incoming first-variation coefficients
on one valley, using the actual level inverses on each rising branch.
The definitions implement the capped and skipped arc formulas of Lemma 3.2. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology

/-- Radius at a height on a specified branch. At attained heights on
an injective branch the level set is a singleton. -/
def branchInverse (f : ℝ → ℝ) (I : Set ℝ) (h : ℝ) := sInf {x | x ∈ I ∧ f x=h}

theorem branchInverse_at {f : ℝ → ℝ} {I : Set ℝ} (inj : InjOn f I) {x : ℝ} (hx : x∈I) :
    branchInverse f I (f x)=x := by
  have eq : {z | z∈I ∧ f z=f x}={x} := by
    ext z; exact ⟨fun hz => inj hz.1 hx hz.2, fun h => by simpa [show z=x from h] using hx⟩
  rw [branchInverse,eq,csInf_singleton]

/-- The first component is the ordinary coefficient and the second is
the incoming coefficient. Both depend on the same perturbation polynomial. -/
def oneValleyVariations (E g Q : ℝ[X]) (p c h : ℝ) : ℝ × ℝ :=
  let f := E.eval
  let U := radialVariation g Q
  let a := branchInverse f (Icc 0 p) (f c)
  let band := U a+g.eval a*Q.eval c
  let v := branchInverse f (Ici c) h
  if h<f c then (U (branchInverse f (Icc 0 p) h),U (branchInverse f (Icc 0 p) h))
  else if h<f p then (band,band+U v-U c)
  else (band-U c+U v,band-U c+U v)

theorem OneValley.initial_values {E g Q : ℝ[X]} {p c r : ℝ} (S : OneValley E.eval p c)
    (whereR : r∈Icc 0 p) (low : E.eval r<E.eval c) :
    oneValleyVariations E g Q p c (E.eval r)=(radialVariation g Q r,radialVariation g Q r) := by
  simp only [oneValleyVariations,low,ite_true,branchInverse_at S.firstRise.injOn whereR]

theorem OneValley.exterior_values {E g Q : ℝ[X]} {p c a r : ℝ} (S : OneValley E.eval p c)
    (whereA : a∈Icc 0 p) (landing : E.eval a=E.eval c) (whereR : c≤r) (high : E.eval p<E.eval r) :
    let V := radialVariation g Q
    let C := V a+g.eval a*Q.eval c-V c
    oneValleyVariations E g Q p c (E.eval r)=(C+V r,C+V r) := by
  have fall := S.descent (left_mem_Icc.mpr S.crest_lt_floor.le) (right_mem_Icc.mpr S.crest_lt_floor.le) S.crest_lt_floor
  have atFloor := landing ▸ branchInverse_at S.firstRise.injOn whereA
  simp only [oneValleyVariations,not_lt.mpr (fall.trans high).le,not_lt.mpr high.le,ite_false,
    atFloor,branchInverse_at S.lastRise.injOn (show r∈Ici c from whereR)]

theorem OneValley.negative_band_test {E g Q : ℝ[X]} {p c a : ℝ} (S : OneValley E.eval p c)
    (whereA : a∈Icc 0 p) (landing : E.eval a=E.eval c)
    (neg : radialVariation g Q a+g.eval a*Q.eval c<0) :
    ∃ h ∈ Ioo (E.eval c) (E.eval p), (oneValleyVariations E g Q p c h).1<0 ∧
      (oneValleyVariations E g Q p c h).2<0 := by
  let V := radialVariation g Q
  let P := V a+g.eval a*Q.eval c
  have cont : Continuous V := intervalIntegral.continuous_primitive
    (fun a b => (g*Q.derivative-g.derivative*Q).continuous.intervalIntegrable a b) 0
  have fall := S.descent (left_mem_Icc.mpr S.crest_lt_floor.le) (right_mem_Icc.mpr S.crest_lt_floor.le) S.crest_lt_floor
  have inside : ∀ᶠ v in 𝓝[>] c, E.eval v<E.eval p :=
    (E.continuous.continuousAt.eventually_lt continuousAt_const fall).filter_mono nhdsWithin_le_nhds
  have cost : ∀ᶠ v in 𝓝[>] c, P+V v-V c<0 :=
    ((show Continuous (fun v => P+V v-V c) from (continuous_const.add cont).sub continuous_const).continuousAt.eventually_lt continuousAt_const
      (show P+V c-V c<0 by rw [add_sub_cancel_right]; exact neg)).filter_mono nhdsWithin_le_nhds
  have above : ∀ᶠ v in 𝓝[>] c, c<v := self_mem_nhdsWithin
  obtain ⟨v,hv,tall,good⟩ := (above.and (inside.and cost)).exists
  have cv : c<v := hv
  have lo := S.lastRise (le_refl c) cv.le cv
  have atFloor := landing ▸ branchInverse_at S.firstRise.injOn whereA
  refine ⟨E.eval v,⟨lo,tall⟩,?_⟩
  simp only [oneValleyVariations,not_lt.mpr lo.le,tall,ite_false,ite_true,atFloor,
    branchInverse_at S.lastRise.injOn (show v∈Ici c from cv.le)]
  exact ⟨neg,good⟩

end SparseLienard
