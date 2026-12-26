module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.CompactBrackets
public import SparseLienard.AlternatingCycles

public section

/-! Simultaneous physical hyperbolicity for an alternating list of
ordinary lower-hit differences. -/
noncomputable section
namespace SparseLienard
open Set Polynomial

/-- A finite alternating set of physical ordinary brackets yields a
nonempty open coefficient set with exactly the prescribed support.
The original coefficient value may be a multiple-cycle parameter. -/
theorem openRealization_of_rotating_brackets {P : ℝ[X]} {m n : ℕ} (dvd : X^2∣P)
    (hm : 2 ≤ m) (odd : Odd m) (h : Fin (n+1) → ℝ) (ord : StrictMono h) (pos : ∀ i, 0<h i)
    (ω : ℝ) (signed : ∀ i, 0<(-1:ℝ)^i.val*(ω*(lowerHit (field P 1) (-1) (h i)-lowerHit (field P 1) 1 (h i))))
    (flights : ∀ y>0, ∀ σ : ℝ, σ=1 ∨ σ= -1 →
      let F := field P 1
      Nonempty (HalfFlight F σ y (lowerHit F σ y))) : openRealization (insert m P.support) n := by

  apply openRealization_of_signed_windows dvd hm odd (fun i => h i.castSucc) (fun i => h i.succ)
    (fun i => (ord (Fin.castSucc_lt_succ (i := i))).le)
    (fun i j ij => ord.monotone (show i.succ≤j.castSucc from ij))
  · intro i y hy σ side
    exact ⟨_,flights y ((pos _).trans_le hy.1) σ (by simpa only [mem_insert_iff,mem_singleton_iff] using side)⟩
  · dsimp only
    intro i
    exact opposite_of_signed_alternation (fun i => lowerHit (field P 1) 1 (h i)-lowerHit (field P 1) (-1) (h i)) ω
      (by simpa only [neg_sub] using signed) i

end SparseLienard
