module
-- Modified to expose ConstantOnCell for the original unfold in ThreeMatches. See PROVENANCE.md.
public import Mathlib.Tactic

@[expose] public section

/-! A three-dimensional cubical intermediate-value lemma. A telescoping
sum of oriented face differences forces one small cube on which none
of the three labels is constant. -/
namespace SparseLienard.CubicalSigns
open Finset
abbrev Grid := ℕ → ℕ → ℕ → ℝ

private def dx (f : Grid) (i j k : ℕ) := f (i+1) j k-f i j k
private def dy (f : Grid) (i j k : ℕ) := f i (j+1) k-f i j k
private def dz (f : Grid) (i j k : ℕ) := f i j (k+1)-f i j k
private def times (f g : Grid) (i j k : ℕ) := f i j k*g i j k

private def xy (a b : Grid) (i j k : ℕ) := dx b i j k-dy a i j k
private def xz (a c : Grid) (i j k : ℕ) := dx c i j k-dz a i j k
private def yz (b c : Grid) (i j k : ℕ) := dy c i j k-dz b i j k
private def charge (f g h : Grid) (i j k : ℕ) :=
  let a := times g (dx h)
  let b := times g (dy h)
  let c := times g (dz h)
  dx (times f (yz b c)) i j k-dy (times f (xz a c)) i j k+dz (times f (xy a b)) i j k

def ConstantOnCell (f : Grid) (i j k : ℕ) : Prop :=
  ∀ a≤1, ∀ b≤1, ∀ c≤1, f (i+a) (j+b) (k+c)=f i j k

private theorem charge_zero (f g h : Grid) (i j k : ℕ)
    (constant : ConstantOnCell f i j k ∨ ConstantOnCell g i j k ∨ ConstantOnCell h i j k) :
    charge f g h i j k=0 := by
  rcases constant with H|H|H <;>
    have v (a b c : ℕ) (ha : a≤1 := by decide) (hb : b≤1 := by decide) (hc : c≤1 := by decide) := H a ha b hb c hc
  all_goals
    have a := v 1 0 0
    have b := v 0 1 0
    have c := v 0 0 1
    have ab := v 1 1 0
    have ac := v 1 0 1
    have bc := v 0 1 1
    have abc := v 1 1 1
    simp only [Nat.add_zero] at a b c ab ac bc
    simp only [charge,dx,dy,dz,xy,xz,yz,times,a,b,c,ab,ac,bc,abc]
    ring

private theorem sum_dx (f : Grid) (n : ℕ) :
    (∑ i∈range n, ∑ j∈range n, ∑ k∈range n, dx f i j k)=
      ∑ j∈range n, ∑ k∈range n, (f n j k-f 0 j k) := by
  simp only [dx,sum_sub_distrib]
  simpa only [sum_sub_distrib] using sum_range_sub (fun i => ∑ j∈range n, ∑ k∈range n, f i j k) n

private theorem sum_dy (f : Grid) (n : ℕ) :
    (∑ i∈range n, ∑ j∈range n, ∑ k∈range n, dy f i j k)=
      ∑ i∈range n, ∑ k∈range n, (f i n k-f i 0 k) := by
  apply sum_congr rfl; intro i _
  simp only [dy,sum_sub_distrib]
  simpa only [sum_sub_distrib] using sum_range_sub (fun j => ∑ k∈range n, f i j k) n

private theorem sum_dz (f : Grid) (n : ℕ) :
    (∑ i∈range n, ∑ j∈range n, ∑ k∈range n, dz f i j k)=
      ∑ i∈range n, ∑ j∈range n, (f i j n-f i j 0) := by
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  exact sum_range_sub (f i j) n

/-- On each pair of exterior grid faces the corresponding label is 0
or 1. There is a single elementary cell with three nonconstant labels. -/
theorem common_cell (f g h : Grid) (n : ℕ) (x0 : ∀ j k, f 0 j k=0) (xn : ∀ j k, f n j k=1)
    (y0 : ∀ i k, g i 0 k=0) (yn : ∀ i k, g i n k=1) (z0 : ∀ i j, h i j 0=0) (zn : ∀ i j, h i j n=1) :
    ∃ i<n, ∃ j<n, ∃ k<n, ¬ConstantOnCell f i j k ∧ ¬ConstantOnCell g i j k ∧ ¬ConstantOnCell h i j k := by
  classical
  let a := times g (dx h)
  let b := times g (dy h)
  let c := times g (dz h)
  have flatY (y : ℕ) (v : ℝ) (face : ∀ i k, g i y k=v) (i k : ℕ) : xz a c i y k=0 := by
    simp only [a,c,xz,dx,dz,times,face]; ring
  have flatZ (z : ℕ) (v : ℝ) (face : ∀ i j, h i j z=v) (i j : ℕ) : xy a b i j z=0 := by
    simp [a,b,xy,dx,dy,times,face]
  have sumXY : (∑ j∈range n, ∑ k∈range n, yz b c n j k)=1 := by
    have y : (∑ j∈range n, ∑ k∈range n, dy c n j k)=∑ k∈range n, (c n n k-c n 0 k) := by
      simp only [dy,sum_sub_distrib]; simpa only [sum_sub_distrib] using sum_range_sub (fun j => ∑ k∈range n, c n j k) n
    have z : (∑ j∈range n, ∑ k∈range n, dz b n j k)=∑ j∈range n, (b n j n-b n j 0) := by
      apply sum_congr rfl; intro j _; exact sum_range_sub (b n j) n
    simp only [yz,sum_sub_distrib]
    rw [y,z]
    simp only [c,b,times,yn,y0,dy,dz,zn,z0,sub_self,mul_zero,one_mul,zero_mul,sub_zero,sum_const_zero]
    simpa only [zn,z0,sub_zero] using sum_range_sub (h n n) n
  have total : (∑ i∈range n, ∑ j∈range n, ∑ k∈range n, charge f g h i j k)=1 := by
    change (∑ i∈range n, ∑ j∈range n, ∑ k∈range n,
      (dx (times f (yz b c)) i j k-dy (times f (xz a c)) i j k+dz (times f (xy a b)) i j k))=1
    simp only [sum_add_distrib,sum_sub_distrib]
    rw [sum_dx,sum_dy,sum_dz]
    simp only [times,xn,x0,flatY n 1 yn,
      flatY 0 0 y0,flatZ n 1 zn,flatZ 0 0 z0,one_mul,zero_mul,mul_zero,sub_zero,sum_const_zero,add_zero]
    exact sumXY
  by_contra missing
  push Not at missing
  have none (i : ℕ) (hi : i<n) (j : ℕ) (hj : j<n) (k : ℕ) (hk : k<n) : charge f g h i j k=0 := by
    apply charge_zero
    by_cases hf : ConstantOnCell f i j k
    · exact Or.inl hf
    by_cases hg : ConstantOnCell g i j k
    · exact Or.inr (.inl hg)
    exact Or.inr (.inr (missing i hi j hj k hk hf hg))
  have empty : (∑ i∈range n, ∑ j∈range n, ∑ k∈range n, charge f g h i j k)=0 :=
    sum_eq_zero (fun i hi => sum_eq_zero (fun j hj => sum_eq_zero (fun k hk =>
      none i (mem_range.mp hi) j (mem_range.mp hj) k (mem_range.mp hk))))
  linarith only [total,empty]

end SparseLienard.CubicalSigns
