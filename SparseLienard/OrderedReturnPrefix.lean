module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.DisjointReturnWindows

@[expose] public section

/-! Extending a finite collection of disjoint physical return intervals
by strict signs at ordered launches. The upper endpoint is retained for
use in the next extension. -/
noncomputable section
namespace SparseLienard
open Set Polynomial Filter

def ReturnWindowPrefix (P : ℝ[X]) (N : ℕ) (bound : ℝ) : Prop :=
  ∃ lo hi : Fin N → ℝ, DisjointReturnWindows P lo hi ∧ ∀ i, hi i≤bound

theorem SignedOrdinaryHits.displacement {P : ℝ[X]} {v ω : ℝ} (A : SignedOrdinaryHits P v ω) :
    0<ω*(-sectionDisplacement P v) := by
  obtain ⟨l,r,⟨L⟩,⟨R⟩,gap⟩ := A
  simpa only [sectionDisplacement,lowerHit_eq L,lowerHit_eq R,neg_sub] using gap

theorem single_return_window {P : ℝ[X]} (dvd : X^2∣P)
    (tail : ∀ σ : ℝ, σ=1 ∨ σ= -1 → Tendsto (fun x => (-P).eval (σ*x)) atTop atTop)
    {a b ω : ℝ} (lt : a<b) (A : SignedOrdinaryHits P a ω) (B : SignedOrdinaryHits P b (-ω)) :
    DisjointReturnWindows P (fun _ : Unit => a) (fun _ => b) := by
  have first := A.displacement
  have second := B.displacement
  obtain ⟨_,_,⟨L⟩,⟨R⟩,_⟩ := B
  refine ⟨fun _ => lt.le,fun _ _ => Subsingleton.elim ..,?_,?_⟩
  · intro i h hh σ side
    have pos := A.choose_spec.choose_spec.1.some.upper_pos.trans_le hh.1
    rcases (show σ=1 ∨ σ= -1 by simpa only [mem_insert_iff,mem_singleton_iff] using side) with rfl|rfl
    · exact R.below_of_reflected_tail dvd (by norm_num) (tail _ (.inl rfl)) ⟨pos,hh.2⟩
    · exact L.below_of_reflected_tail dvd (by norm_num) (tail _ (.inr rfl)) ⟨pos,hh.2⟩
  · intro i
    rcases mul_pos_iff.mp first with t|t
    · exact .inl ⟨neg_pos.mp t.2,(neg_lt_zero.mp ((mul_pos_iff.mp second).resolve_left
        (fun v => (neg_lt_zero.mpr t.1).not_gt v.1)).2)⟩
    · exact .inr ⟨neg_lt_zero.mp t.2,neg_pos.mp ((mul_pos_iff.mp second).resolve_right
        (fun v => (neg_pos.mpr t.1).not_gt v.1)).2⟩

theorem DisjointReturnWindows.toPrefix {ι : Type*} [Fintype ι] {P : ℝ[X]} {lo hi : ι → ℝ}
    (W : DisjointReturnWindows P lo hi) {b : ℝ} (stop : ∀ i, hi i≤b) :
    ReturnWindowPrefix P (Fintype.card ι) b := by
  let e := (Fintype.equivFin ι).symm
  exact ⟨lo ∘ e,hi ∘ e,⟨fun i => W.span (e i),fun a b => e.injective (W.unique a b),
    fun i => W.flights (e i),fun i => W.opposite (e i)⟩,fun i => stop (e i)⟩

/-- Two separated compact brackets followed by all the old ordinary windows. -/
theorem prepend_two_ordinary_brackets {P : ℝ[X]} (dvd : X^2∣P)
    (tail : ∀ σ : ℝ, σ=1 ∨ σ= -1 → Tendsto (fun x => (-P).eval (σ*x)) atTop atTop)
    {n : ℕ} {y : Fin (n+1) → ℝ} (inc : StrictMono y) (old : ∀ i, SignedOrdinaryHits P (y i) ((-1:ℝ)^i.val))
    {x p q z : ℝ} (xp : x<p) (pq : p<q) (qz : q<z) (zy : z<y 0)
    (first : SignedOrdinaryHits P x 1) (left : SignedOrdinaryHits P p (-1))
    (right : SignedOrdinaryHits P q (-1)) (last : SignedOrdinaryHits P z 1) :
    ReturnWindowPrefix P (n+2) (y (Fin.last n)) := by
  have A := single_return_window dvd tail xp first left
  have B := single_return_window dvd tail qz right (by simpa using last)
  have V := signed_disjoint_windows dvd tail y (.inl inc) 1 (by simpa using old)
  have Z := A.join B (fun _ _ => pq.le)
  have before (i) : z≤y i := zy.le.trans (inc.monotone (Fin.zero_le i))
  have full := Z.join V (by
    rintro (i|i) j
    · exact (pq.trans qz).le.trans (le_min (before _) (before _))
    · exact le_min (before _) (before _))
  have total := full.toPrefix (b := y (Fin.last n)) (by
    rintro ((i|i)|i)
    · exact (pq.trans qz).le.trans (before _)
    · exact before _
    · exact max_le (inc.monotone (Fin.le_last _)) (inc.monotone (Fin.le_last _)))
  simpa [Nat.add_comm] using total

theorem ReturnWindowPrefix.append {P : ℝ[X]} {N : ℕ} {a b ω : ℝ} (V : ReturnWindowPrefix P N a)
    (dvd : X^2∣P) (tail : ∀ σ : ℝ, σ=1 ∨ σ= -1 → Tendsto (fun x => (-P).eval (σ*x)) atTop atTop)
    (lt : a<b) (A : SignedOrdinaryHits P a ω) (B : SignedOrdinaryHits P b (-ω)) :
    ReturnWindowPrefix P (N+1) b := by
  obtain ⟨lo,hi,W,bound⟩ := V
  have joined := W.join (single_return_window dvd tail lt A B) (fun i _ => bound i)
  simpa using joined.toPrefix (b := b) (by rintro (i|i); exacts [(bound i).trans lt.le,le_rfl])

theorem ReturnWindowPrefix.take {P : ℝ[X]} {m n : ℕ} {b : ℝ} (V : ReturnWindowPrefix P n b) (le : m≤n) :
    ReturnWindowPrefix P m b := by
  obtain ⟨lo,hi,W,bound⟩ := V
  let f := Fin.castLE le
  refine ⟨lo ∘ f,hi ∘ f,⟨fun i => W.span (f i),fun a b => Fin.castLE_injective le (W.unique a b),
    fun i => W.flights (f i),fun i => W.opposite (f i)⟩,fun i => bound (f i)⟩

theorem ReturnWindowPrefix.open_family {P : ℝ[X]} {N m : ℕ} {b : ℝ} (V : ReturnWindowPrefix P N b)
    (dvd : X^2∣P) (hm : 2 ≤ m) (odd : Odd m) : openRealization (insert m P.support) N := by
  obtain ⟨_,_,W,_⟩ := V
  simpa using (W.realization dvd hm odd).2

end SparseLienard
