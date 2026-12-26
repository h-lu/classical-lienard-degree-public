module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.CapArcSelection

@[expose] public section

/-! A completed valley consists of a rising segment up to the landing
and the interval skipped by the inward envelope to the floor. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology

/-- The consecutive completed physical valleys up to radius `u`. -/
inductive ValleyHistory (E : ℝ[X]) : ℝ → Type where
  | axis : ValleyHistory E 0
  | snoc {u : ℝ} (old : ValleyHistory E u) (a c : ℝ) (ua : u<a) (ac : a<c)
      (rise : StrictMonoOn E.eval (Icc u a)) (level : E.eval a=E.eval c)
      (interiorHigh : ∀ y∈Ioo a c, E.eval c<E.eval y) (critical : E.derivative.eval c=0) :
      ValleyHistory E c

namespace ValleyHistory
variable {E Q R g k : ℝ[X]} {u a c h A : ℝ}

def offset (g Q : ℝ[X]) : {u : ℝ} → ValleyHistory E u → ℝ
  | _, .axis => 0
  | _, .snoc old a c .. => old.offset g Q+
      (radialVariation g Q a-radialVariation g Q c+g.eval a*Q.eval c)

theorem nonneg (H : ValleyHistory E u) : 0≤u := by
  induction H with
  | axis => exact le_rfl
  | snoc _ _ _ ua ac _ _ _ _ ih => exact ih.trans (ua.trans ac).le

theorem rise_above_start (ua : u<a) (rise : StrictMonoOn E.eval (Icc u a))
    (later : ∀ y∈Ioc a A, E.eval a≤E.eval y) : ∀ y∈Ioc u A, E.eval u<E.eval y := by
  intro y hy
  rcases le_or_gt y a with small|large
  · exact rise (left_mem_Icc.mpr ua.le) ⟨hy.1.le,small⟩ hy.1
  · exact (rise (left_mem_Icc.mpr ua.le) (right_mem_Icc.mpr ua.le) ua).trans_le (later y ⟨large,hy.2⟩)

theorem above_landing (level : E.eval a=E.eval c) (interiorHigh : ∀ y∈Ioo a c, E.eval c<E.eval y)
    (after : ∀ y∈Ioc c A, E.eval c<E.eval y) : ∀ y∈Ioc a A, E.eval a≤E.eval y := by
  intro y hy
  rw [level]
  rcases lt_trichotomy y c with early|rfl|late
  · exact (interiorHigh y ⟨hy.1,early⟩).le
  · rfl
  · exact (after y ⟨late,hy.2⟩).le

/-- On a common cut, the entire radial prefix through a completed floor
has the sum of the moving-landing corrections for all earlier valleys. -/
theorem capArc (H : ValleyHistory E u) (uA : u≤A) (low : E.eval u<h)
    (after : ∀ y∈Ioc u A, E.eval u<E.eval y)
    (gd : ∀ x, E.derivative.eval x=x*g.eval x) (kd : ∀ x, Q.derivative.eval x=x*k.eval x)
    {s : ℝ → ℝ} (sd : HasDerivAt s 0 0) (sz : s 0=0) :
    CapArc (fun t => profileCap E Q R (t,s t) h A) g k 0 u
      (E.eval u*k.eval u-E.eval 0*k.eval 0-(H.offset g Q+radialVariation g Q u)) := by
  induction H with
  | axis =>
    have flat := CapArc.flat (F := fun t => profileCap E Q R (t,s t) h A) g k
      (u := 0) (v := 0) (le_refl (0:ℝ)) (fun _ hx => (lt_asymm hx.1 hx.2).elim)
    simpa [offset,radialVariation] using flat
  | @snoc u old a c ua ac rise level interiorHigh critical ih =>
    have later := above_landing level interiorHigh after
    have growth := rise (left_mem_Icc.mpr ua.le) (right_mem_Icc.mpr ua.le) ua
    have first := ih ((ua.trans ac).le.trans uA) (growth.trans (level.trans_lt low)) (rise_above_start ua rise later)
    have up := CapArc.rise (F := fun t => profileCap E Q R (t,s t) h A) ua.le gd kd
      (fun x hx => capGerm_on_rise sd sz rise (ac.le.trans uA) (level.le.trans low.le) later hx.1.le hx.2)
    have flat := CapArc.flat (F := fun t => profileCap E Q R (t,s t) h A) g k ac.le
      (fun x hx => capGerm_on_skipped sd sz uA low interiorHigh after hx.1 hx.2.le)
    have cp := old.nonneg.trans_lt (ua.trans ac)
    have gz := (mul_eq_zero.mp ((gd c).symm.trans critical)).resolve_left cp.ne'
    convert (first.join up).join flat using 1
    simp only [offset,level,gz]; ring

/-- The axis is the unique suffix minimum before all completed valleys. -/
theorem axis_germ (H : ValleyHistory E u) (uA : u≤A) (low : E.eval u<h)
    (after : ∀ y∈Ioc u A, E.eval u<E.eval y)
    {s : ℝ → ℝ} (sd : HasDerivAt s 0 0) (sz : s 0=0) :
    CapGerm (fun t => profileCap E Q R (t,s t) h A) 0 (E.eval 0) (Q.eval 0) := by
  induction H with
  | axis =>
    exact capGerm_of_minimum sd sz (left_mem_Icc.mpr uA)
      (fun y hy ne => after y ⟨lt_of_le_of_ne hy.1 ne.symm,hy.2⟩) low
  | snoc old a c ua ac rise level interiorHigh _ ih =>
    have later := above_landing level interiorHigh after
    have growth := rise (left_mem_Icc.mpr ua.le) (right_mem_Icc.mpr ua.le) ua
    exact ih ((ua.trans ac).le.trans uA) (growth.trans (level.trans_lt low)) (rise_above_start ua rise later)

end ValleyHistory
end SparseLienard
