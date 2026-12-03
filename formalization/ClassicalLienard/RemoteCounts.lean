import ClassicalLienard.MainTheorem

noncomputable section
namespace ClassicalLienard
open Set Filter SparseLienard
open scoped ENNReal

theorem OpenCycles.of_le {n k l : ℕ} (F : OpenCycles n k) (small : l≤k) : OpenCycles n l := by
  obtain ⟨U,op,inh,all⟩ := F
  refine ⟨U,op,inh,fun a ha => ?_⟩
  obtain ⟨nz,deg,O,inj,orbits⟩ := all a ha
  let f : Fin l → Fin k := Fin.castLE small
  exact ⟨nz,deg,O ∘ f,inj.comp (fun _ _ eq => Fin.ext (congrArg (fun j : Fin k => j.val) eq)),fun i => orbits (f i)⟩

def remoteCount (e : Fin 4) : ℕ := ![9,10,13,14] e

/-- Proposition 5.1 as an exact-degree existence statement. Its
published constants also follow from the larger families in Theorem 1.1. -/
theorem remote_count_bound (h : ℕ) (hp : 1≤h) (e : Fin 4) :
    OpenCycles (10+4*h+e.val) (14*h+remoteCount e) := by
  have fam := exact_degree_open (n:=10+4*h+e.val) (by omega)
  apply fam.of_le
  have raw := Nat.le_ceil (((7:ℝ)*(10+4*h+e.val:ℕ)-48)/2)
  change ((7:ℝ)*((10+4*h+e.val:ℕ):ℝ)-48)/2≤(lowerBound (10+4*h+e.val):ℝ) at raw
  apply (Nat.cast_le (α:=ℝ)).mp
  fin_cases e <;> norm_num [remoteCount] at raw ⊢ <;> push_cast at raw ⊢ <;> linarith only [raw]

/-- The final linear estimate in Proposition 5.1, with the exact-degree
hyperbolic supremum interpreted in the extended nonnegative reals. -/
theorem remote_linear_bound {n : ℕ} (hn : 14≤n) :
    ENNReal.ofReal (((7:ℝ)*n-63)/2)≤hyperbolicSup n := by
  have bound : ((7:ℝ)*n-63)/2 ≤ (lowerBound n : ℝ) :=
    (show ((7:ℝ)*n-63)/2≤((7:ℝ)*n-48)/2 by linarith).trans (Nat.le_ceil _)
  exact (by simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal bound :
    ENNReal.ofReal (((7:ℝ)*n-63)/2)≤(lowerBound n:ℝ≥0∞)).trans (exact_degree_open hn).le_hyperbolicSup

end ClassicalLienard

