module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.MarkLists

public section

noncomputable section
namespace ClassicalLienard
open Set

theorem alternating_cross {a b u v : ℝ} (au : 0<a*u) (bv : 0<b*v) (opposite : a*b<0) : u*v<0 := by
  have both := mul_pos au bv
  rw [mul_mul_mul_comm] at both
  exact (mul_pos_iff.mp both).resolve_left (fun h => opposite.not_gt h.1) |>.2

theorem consecutive_signed {r : ℕ} {c : ℝ} {f : Fin (r+1) → ℝ}
    (signs : ∀ i, 0<(c*(-1:ℝ)^i.val)*f i) (i : Fin r) : f i.castSucc*f i.succ<0 := by
  have pos := signs i.castSucc
  have ne := (mul_ne_zero_iff.mp pos.ne').1
  apply alternating_cross pos (signs i.succ)
  simp only [Fin.val_castSucc,Fin.val_succ,pow_succ]
  change c*(-1:ℝ)^i.val≠0 at ne
  nlinarith only [sq_pos_of_ne_zero ne]

/-- Reverse the positive list, merge its common sign with the first
negative-depth sign, and then follow the increasing depths. -/
theorem join_entrances {a d : ℕ} (p : Fin (a+1) → ℝ) (v : Fin (d+1) → ℝ) (D : ℝ → ℝ)
    (pos : ∀ i, 0<p i) (dep : ∀ i, 0<v i) (pi : StrictMono p) (vi : StrictMono v)
    (ps : ∀ i, 0< -((-1:ℝ)^i.val)*D (p i)) (vs : ∀ i, 0< -((-1:ℝ)^i.val)*D (-v i)) :
    ∃ h : Fin ((a+d)+1) → ℝ, StrictAnti h ∧
      (∀ i, 0<(-((-1:ℝ)^a)*(-1:ℝ)^i.val)*D (h i)) ∧ h (Fin.last (a+d))= -v (Fin.last d) := by
  let u := fun i : Fin a => p i.rev.succ
  let w := fun i : Fin (d+1) => -v i
  let h := Fin.append u w
  have antiP : StrictAnti u := fun i j ij => pi (Fin.succ_lt_succ_iff.mpr (Fin.rev_lt_rev.mpr ij))
  have antiV : StrictAnti w := fun i j ij => neg_lt_neg (vi ij)
  have anti : StrictAnti h := by
    have inc := strict_append (u:=fun i => -u i) (v:=fun i => -w i) (fun i j ij => neg_lt_neg (antiP ij))
      (fun i j ij => neg_lt_neg (antiV ij)) (fun i j => neg_lt_neg ((neg_neg_of_pos (dep j)).trans (pos i.rev.succ)))
    have eq : (fun i => -h i)=Fin.append (fun i => -u i) (fun j => -w j) := by
      funext i; exact Fin.addCases (fun i => by simp [h]) (fun j => by simp [h]) i
    rw [← eq] at inc
    exact fun i j ij => neg_lt_neg_iff.mp (inc ij)
  have cancel (k : ℕ) : (-1:ℝ)^k*(-1:ℝ)^k=1 := by rcases neg_one_pow_eq_or ℝ k with e|e <;> rw [e] <;> norm_num
  have signs (i : Fin (a+(d+1))) : 0<(-((-1:ℝ)^a)*(-1:ℝ)^i.val)*D (h i) := by
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · rw [Fin.val_castAdd,show h (Fin.castAdd (d+1) k)=p k.rev.succ by simp [h,u]]
      have sum : k.val+k.rev.succ.val=a := by change k.val+(a-(k.val+1)+1)=a; omega
      have factor : -((-1:ℝ)^a)*(-1:ℝ)^k.val= -((-1:ℝ)^k.rev.succ.val) := by
        calc _ = -((-1:ℝ)^k.val*(-1:ℝ)^k.rev.succ.val)*(-1:ℝ)^k.val := by rw [← pow_add,sum]
             _ = _ := by linear_combination -((-1:ℝ)^k.rev.succ.val)*(cancel k.val)
      rw [factor]; exact ps _
    · rw [Fin.val_natAdd,show h (Fin.natAdd a k)= -v k by simp [h,w],pow_add]
      have factor : -((-1:ℝ)^a)*((-1:ℝ)^a*(-1:ℝ)^k.val)= -((-1:ℝ)^k.val) := by
        linear_combination -((-1:ℝ)^k.val)*(cancel a)
      rw [factor]; exact vs k
  refine ⟨h,anti,signs,?_⟩
  have last : Fin.last (a+d)=Fin.natAdd a (Fin.last d) := Fin.ext (by simp)
  rw [last]; exact Fin.append_right u w (Fin.last d)

end ClassicalLienard

