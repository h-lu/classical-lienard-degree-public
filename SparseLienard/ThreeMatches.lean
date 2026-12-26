module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.CubicalSigns

@[expose] public section

/-! The three-dimensional Poincaré–Miranda theorem on a rectangular box.
The proof uses the finite cubical sign lemma and compactness. -/
noncomputable section
namespace SparseLienard
open Set
abbrev Triple := ℝ × ℝ × ℝ

def rectangle (x y : Triple) : Set Triple :=
  Icc x.1 y.1 ×ˢ (Icc x.2.1 y.2.1 ×ˢ Icc x.2.2 y.2.2)

private def cube := rectangle (0,0,0) (1,1,1)

private def coord (n i : ℕ) : ℝ := (min i n : ℕ)/ (n:ℝ)
private def gridPoint (n i j k : ℕ) : Triple := (coord n i,coord n j,coord n k)

private theorem coord_mem {n : ℕ} (np : 0<n) (i : ℕ) : coord n i∈Icc 0 1 := by
  have p : 0<(n:ℝ) := by exact_mod_cast np
  refine ⟨div_nonneg (Nat.cast_nonneg _) p.le,(div_le_one p).mpr ?_⟩
  exact_mod_cast min_le_right i n

private theorem coord_close {n i a : ℕ} (hn : i<n) (ha : a≤1) :
    dist (coord n i) (coord n (i+a))≤1/(n:ℝ) := by
  have hp : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  simp only [coord,min_eq_left hn.le,min_eq_left (show i+a≤n by omega),Nat.cast_add,Real.dist_eq,← sub_div,
    sub_add_cancel_left,abs_div,abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  rw [abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast ha

private def color (f : Triple → ℝ) (n : ℕ) : CubicalSigns.Grid := fun i j k =>
  if 0<f (gridPoint n i j k) then 1 else 0

private theorem different_sign_small {x y η : ℝ} (ne : (if 0<x then (1:ℝ) else 0)≠(if 0<y then 1 else 0))
    (close : dist x y<η) : |x|<η := by
  rw [Real.dist_eq] at close
  obtain ⟨a,b⟩ := abs_lt.mp close
  split_ifs at ne with hx hy hy
  · contradiction
  · rw [abs_of_pos hx]; linarith
  · rw [abs_of_nonpos (le_of_not_gt hx)]; linarith
  · contradiction

/-- If the ith residual is strictly negative and positive on its two
opposite cube faces, one point makes the three residuals zero. -/
private theorem three_matches_on_cube (F : Triple → Triple) (cont : ContinuousOn F cube)
    (x0 : ∀ p∈cube, p.1=0 → (F p).1<0) (x1 : ∀ p∈cube, p.1=1 → 0<(F p).1)
    (y0 : ∀ p∈cube, p.2.1=0 → (F p).2.1<0) (y1 : ∀ p∈cube, p.2.1=1 → 0<(F p).2.1)
    (z0 : ∀ p∈cube, p.2.2=0 → (F p).2.2<0) (z1 : ∀ p∈cube, p.2.2=1 → 0<(F p).2.2) :
    ∃ p∈cube, F p=(0,0,0) := by
  have compact : IsCompact cube := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  suffices limit : (0,0,0)∈closure (F '' cube) by
    rw [(compact.image_of_continuousOn cont).isClosed.closure_eq] at limit
    exact limit
  apply Metric.mem_closure_iff.mpr
  intro η ep
  obtain ⟨δ,dp,uniform⟩ := Metric.uniformContinuousOn_iff.mp (compact.uniformContinuousOn_of_continuous cont) η ep
  obtain ⟨m,close⟩ := exists_nat_one_div_lt dp
  let n := m+1
  have np : 0<n := Nat.succ_pos _
  have fine : 1/(n:ℝ)<δ := by simpa [n] using close
  let pt := gridPoint n
  have domain (i j k : ℕ) : pt i j k∈cube := ⟨coord_mem np _,coord_mem np _,coord_mem np _⟩
  have at0 : coord n 0=0 := by simp [coord]
  have at1 : coord n n=1 := by simp [coord,np.ne']
  let f := fun x : Triple => (F x).1
  let g := fun x : Triple => (F x).2.1
  let h := fun x : Triple => (F x).2.2
  obtain ⟨i,hi,j,hj,k,hk,fc,gc,hc⟩ := CubicalSigns.common_cell (color f n) (color g n) (color h n) n
    (fun j k => ite_eq_right (x0 _ (domain 0 j k) at0).not_gt) (fun j k => ite_eq_left (x1 _ (domain n j k) at1))
    (fun i k => ite_eq_right (y0 _ (domain i 0 k) at0).not_gt) (fun i k => ite_eq_left (y1 _ (domain i n k) at1))
    (fun i j => ite_eq_right (z0 _ (domain i j 0) at0).not_gt) (fun i j => ite_eq_left (z1 _ (domain i j n) at1))
  let p := pt i j k
  have near {v : Triple → ℝ} (varies : ¬CubicalSigns.ConstantOnCell (color v n) i j k)
      (le : ∀ x y, dist (v x) (v y)≤dist (F x) (F y)) : |v p|<η := by
    unfold CubicalSigns.ConstantOnCell at varies
    push Not at varies
    obtain ⟨a,ha,b,hb,c,hc',ne⟩ := varies
    let q := pt (i+a) (j+b) (k+c)
    have cmp : dist p q≤1/(n:ℝ) := by
      change max (dist (coord n i) (coord n (i+a))) (max (dist (coord n j) (coord n (j+b)))
        (dist (coord n k) (coord n (k+c))))≤_
      exact max_le (coord_close hi ha) (max_le (coord_close hj hb) (coord_close hk hc'))
    exact different_sign_small ne.symm ((le p q).trans_lt (uniform p (domain ..) q (domain ..) (cmp.trans_lt fine)))
  have smallx := near fc (fun x y => le_max_left _ _)
  have smally := near gc (fun x y => (le_max_left _ _).trans (le_max_right _ _))
  have smallz := near hc (fun x y => (le_max_right _ _).trans (le_max_right _ _))
  refine ⟨F p,mem_image_of_mem F (domain ..),?_⟩
  rw [dist_comm]
  simpa only [Prod.dist_eq,Real.dist_eq,sub_zero] using max_lt smallx (max_lt smally smallz)

/-- The same theorem in the original coordinates of a nondegenerate box. -/
theorem three_matches (F : Triple → Triple) {lo hi : Triple} (width : lo.1<hi.1 ∧ lo.2.1<hi.2.1 ∧ lo.2.2<hi.2.2)
    (cont : ContinuousOn F (rectangle lo hi))
    (x0 : ∀ p∈rectangle lo hi, p.1=lo.1 → (F p).1<0) (x1 : ∀ p∈rectangle lo hi, p.1=hi.1 → 0<(F p).1)
    (y0 : ∀ p∈rectangle lo hi, p.2.1=lo.2.1 → (F p).2.1<0) (y1 : ∀ p∈rectangle lo hi, p.2.1=hi.2.1 → 0<(F p).2.1)
    (z0 : ∀ p∈rectangle lo hi, p.2.2=lo.2.2 → (F p).2.2<0) (z1 : ∀ p∈rectangle lo hi, p.2.2=hi.2.2 → 0<(F p).2.2) :
    ∃ p∈rectangle lo hi, F p=(0,0,0) := by
  let s := fun (a b x : ℝ) => a+(b-a)*x
  let map := fun x : Triple => (s lo.1 hi.1 x.1,s lo.2.1 hi.2.1 x.2.1,s lo.2.2 hi.2.2 x.2.2)
  have mc : Continuous map := by dsimp [map,s]; fun_prop
  have into {x : Triple} (hx : x∈cube) : map x∈rectangle lo hi := by
    have side {a b v : ℝ} (ab : a<b) (loc : v∈Icc 0 1) : s a b v∈Icc a b := by
      dsimp only [s]; exact ⟨by nlinarith only [mul_nonneg (sub_pos.mpr ab).le loc.1],by
        nlinarith only [mul_nonneg (sub_pos.mpr ab).le (sub_nonneg.mpr loc.2)]⟩
    exact ⟨side width.1 hx.1,side width.2.1 hx.2.1,side width.2.2 hx.2.2⟩
  obtain ⟨v,hv,zero⟩ := three_matches_on_cube (F ∘ map) (cont.comp mc.continuousOn (fun _ hx => into hx))
    (fun p hp eq => x0 _ (into hp) (by simp [map,s,eq])) (fun p hp eq => x1 _ (into hp) (by simp [map,s,eq]))
    (fun p hp eq => y0 _ (into hp) (by simp [map,s,eq])) (fun p hp eq => y1 _ (into hp) (by simp [map,s,eq]))
    (fun p hp eq => z0 _ (into hp) (by simp [map,s,eq])) (fun p hp eq => z1 _ (into hp) (by simp [map,s,eq]))
  exact ⟨map v,into hv,zero⟩

end SparseLienard
