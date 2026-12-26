module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.CompactOrdinaryWindows
public import SparseLienard.ReflectedFlightDomain

@[expose] public section

/-! Disjoint physical first-return brackets can be indexed by any finite
type. A single perturbation regularizes all brackets simultaneously. -/
noncomputable section
namespace SparseLienard
open Set Polynomial Filter Hilbert16Target
attribute [local irreducible] field lowerHit
set_option maxHeartbeats 700000

def sectionDisplacement (P : ℝ[X]) (h : ℝ) := lowerHit (field P 1) 1 h-lowerHit (field P 1) (-1) h

structure DisjointReturnWindows {ι : Type*} (P : ℝ[X]) (lo hi : ι → ℝ) : Prop where
  span : ∀ i, lo i≤hi i
  unique : ∀ {i j h}, h∈Ioo (lo i) (hi i) → h∈Ioo (lo j) (hi j) → i=j
  flights : ∀ i h, h∈Icc (lo i) (hi i) → ∀ σ∈({(1:ℝ),-1}:Set ℝ), ∃ b, Nonempty (HalfFlight (field P 1) σ h b)
  opposite : ∀ i, (sectionDisplacement P (lo i)<0 ∧ 0<sectionDisplacement P (hi i)) ∨
    (0<sectionDisplacement P (lo i) ∧ sectionDisplacement P (hi i)<0)

theorem DisjointReturnWindows.join {ι κ : Type*} {P : ℝ[X]} {l u : ι → ℝ} {v w : κ → ℝ}
    (A : DisjointReturnWindows P l u) (B : DisjointReturnWindows P v w) (separate : ∀ i j, u i≤v j) :
    DisjointReturnWindows P (Sum.elim l v) (Sum.elim u w) where
  span := by rintro (i|i); exacts [A.span i,B.span i]
  unique := by
    rintro (i|i) (j|j) h hx hy
    · exact congrArg Sum.inl (A.unique hx hy)
    · exact False.elim ((hx.2.trans_le (separate i j)).not_ge hy.1.le)
    · exact False.elim ((hy.2.trans_le (separate j i)).not_ge hx.1.le)
    · exact congrArg Sum.inr (B.unique hx hy)
  flights := by rintro (i|i); exacts [A.flights i,B.flights i]
  opposite := by rintro (i|i); exacts [A.opposite i,B.opposite i]

theorem signed_disjoint_windows {P : ℝ[X]} {n : ℕ} (dvd : X^2∣P)
    (tail : ∀ σ : ℝ, σ=1 ∨ σ= -1 → Tendsto (fun x => (-P).eval (σ*x)) atTop atTop)
    (h : Fin (n+1) → ℝ) (order : StrictMono h ∨ StrictAnti h) (ω : ℝ)
    (marks : ∀ i, SignedOrdinaryHits P (h i) (ω*(-1:ℝ)^i.val)) :
    DisjointReturnWindows P (fun i : Fin n => min (h i.castSucc) (h i.succ))
      (fun i : Fin n => max (h i.castSucc) (h i.succ)) := by
  have hp (i) : 0<h i := (marks i).choose_spec.choose_spec.1.some.upper_pos
  have signed (i) : 0<(-1:ℝ)^i.val*(ω*(-sectionDisplacement P (h i))) := by
    obtain ⟨l,r,⟨L⟩,⟨R⟩,gt⟩ := marks i
    rw [sectionDisplacement,lowerHit_eq R,lowerHit_eq L]
    linarith only [gt]
  have unique {i j : Fin n} {v : ℝ} (ij : i<j)
      (vi : v∈Ioo (min (h i.castSucc) (h i.succ)) (max (h i.castSucc) (h i.succ)))
      (vj : v∈Ioo (min (h j.castSucc) (h j.succ)) (max (h j.castSucc) (h j.succ))) : False := by
    have gap : i.succ≤j.castSucc := ij
    rcases order with inc|dec
    · rw [max_eq_right (inc.monotone (Fin.castSucc_lt_succ (i := i)).le)] at vi
      rw [min_eq_left (inc.monotone (Fin.castSucc_lt_succ (i := j)).le)] at vj
      exact (vi.2.trans_le (inc.monotone gap)).not_ge vj.1.le
    · rw [min_eq_right (dec.antitone (Fin.castSucc_lt_succ (i := i)).le)] at vi
      rw [max_eq_left (dec.antitone (Fin.castSucc_lt_succ (i := j)).le)] at vj
      exact (vj.2.trans_le (dec.antitone gap)).not_ge vi.1.le
  refine ⟨fun _ => min_le_max,fun {i j _} vi vj => ?_,?_,?_⟩
  · rcases lt_trichotomy i j with lt|eq|gt
    · exact (unique lt vi vj).elim
    · exact eq
    · exact (unique gt vj vi).elim
  · intro i v hv σ side
    have pos := (lt_min (hp i.castSucc) (hp i.succ)).trans_le hv.1
    have sides : σ=1 ∨ σ= -1 := by simpa only [mem_insert_iff,mem_singleton_iff] using side
    have unit : σ*σ=1 := by rcases sides with rfl|rfl <;> norm_num
    have below (j) (le : v≤h j) : ∃ b, Nonempty (HalfFlight (field P 1) σ v b) := by
      obtain ⟨_,_,⟨L⟩,⟨R⟩,_⟩ := marks j
      rcases sides with rfl|rfl
      · exact R.below_of_reflected_tail dvd unit (tail _ (.inl rfl)) ⟨pos,le⟩
      · exact L.below_of_reflected_tail dvd unit (tail _ (.inr rfl)) ⟨pos,le⟩
    exact (le_max_iff.mp hv.2).elim (below i.castSucc) (below i.succ)
  · intro i
    have pair := opposite_of_signed_alternation (fun i => sectionDisplacement P (h i)) ω signed i
    rcases le_total (h i.castSucc) (h i.succ) with le|le
    · simpa only [min_eq_left le,max_eq_right le] using pair
    · rw [min_eq_right le,max_eq_left le]; exact pair.elim (fun x => Or.inr x.symm) (fun x => Or.inl x.symm)

/-- Every bracket has an isolated image in the starting field. A shared
regular coefficient gives a full-dimensional open family on its support. -/
theorem DisjointReturnWindows.realization {ι : Type*} [Fintype ι] {P : ℝ[X]} {m : ℕ} {lo hi : ι → ℝ}
    (A : DisjointReturnWindows P lo hi) (dvd : X^2∣P) (hm : 2 ≤ m) (odd : Odd m) :
    (∃ O : ι → Set Plane, Function.Injective O ∧ ∀ i, PeriodicOrbit (field P 1) (O i) ∧
      IsolatedOrbit (field P 1) (O i) ∧ ∃ v∈Ioo (lo i) (hi i), O i∩upperAxis={axis v}) ∧
      openRealization (insert m P.support) (Fintype.card ι) := by
  have zero := ((double_zero_iff _).mp dvd).1
  have each (i) := orbit_in_bracket (P := P) (ε := 1) zero (A.span i) (A.flights i) (A.opposite i)
  choose v hv O orbit mark using each
  constructor
  · refine ⟨O,fun i j eq => A.unique (i := i) (j := j) (h := v i) (hv i) ?_,fun i => ⟨orbit i,?_,v i,hv i,mark i⟩⟩
    · have same := axis_injective (singleton_eq_singleton_iff.mp ((mark i).symm.trans ((congrArg (· ∩ upperAxis) eq).trans (mark j))))
      exact same ▸ hv j
    · apply isolated_orbit_of_analytic_gap dvd zero_lt_one (orbit i) (mark i) (Ioo_subset_Icc_self (hv i)) isPreconnected_Icc
      · intro y inside
        obtain ⟨_,⟨R⟩⟩ := A.flights i y inside 1 (by simp)
        obtain ⟨_,⟨L⟩⟩ := A.flights i y inside (-1) (by simp)
        exact (analytic_lowerHit zero one_ne_zero R).sub (analytic_lowerHit zero (by norm_num) L)
      · refine ⟨lo i,left_mem_Icc.mpr (A.span i),?_⟩
        have nz := (A.opposite i).elim (fun x => x.1.ne) (fun x => x.1.ne')
        exact sub_ne_zero.mp nz
  · let e := (Fintype.equivFin ι).symm
    obtain ⟨a,_,supp,y,b,tests⟩ := regular_matches_in_windows dvd hm odd (lo ∘ e) (hi ∘ e)
      (fun i => A.span (e i)) (fun i => A.flights (e i)) (fun i => A.opposite (e i)) (U := univ) Filter.univ_mem
    have inject : Function.Injective y := fun i j eq => e.injective (A.unique (i := e i) (j := e j)
      (h := y i) (tests i).1 (eq ▸ (tests j).1))
    exact openRealization_of_matches_on_support supp
      (by simp [show 0≠m by omega,mem_support_iff,coeff_zero_eq_eval_zero,zero]) y b inject
      (fun i => (tests i).2.1.some) (fun i => (tests i).2.2.1.some) (fun i => (tests i).2.2.2)

end SparseLienard
