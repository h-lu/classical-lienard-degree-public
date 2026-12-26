module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.PreparedHyperbolicity

@[expose] public section

/-! Joining disjoint ordinary launch windows on a *single* physical field.
The endpoint orientations of the two blocks are independent. Each retained
window has its own axis mark before and after one common coefficient change. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial Hilbert16Target
open scoped Topology

structure OrdinaryWindowRealization (P : ℝ[X]) (m : ℕ) {n : ℕ} (lo hi : Fin n → ℝ) : Prop where
  isolated : MarkedOrbitsIn lo hi (fun O => PeriodicOrbit (field P 1) O ∧ IsolatedOrbit (field P 1) O)
  regular : ∀ U∈𝓝 (0:ℝ), ∃ a∈U, let W := P+C a*X^m
    W.support=insert m P.support ∧ MarkedOrbitsIn lo hi (HyperbolicLimitCycle (field W 1)) ∧
      ∃ V : Set (↥(insert m P.support) → ℝ), IsOpen V ∧ (fun i => W.coeff i.val)∈V ∧
        ∀ c∈V, (primitive (insert m P.support) c).support=insert m P.support ∧
          MarkedOrbitsIn lo hi (HyperbolicLimitCycle (field (primitive (insert m P.support) c) 1))

theorem OrdinaryWindowRealization.open_family {P : ℝ[X]} {m n : ℕ} {lo hi : Fin n → ℝ}
    (windows : OrdinaryWindowRealization P m lo hi) : openRealization (insert m P.support) n := by
  obtain ⟨_,_,_,_,V,op,center,all⟩ := windows.regular univ Filter.univ_mem
  refine ⟨V,op,⟨_,center⟩,fun c hc => ?_⟩
  obtain ⟨supp,O,inj,cycles⟩ := all c hc
  exact ⟨supp,O,inj,fun i => (cycles i).1⟩

private theorem marked_of_ordered {n : ℕ} {lo hi : Fin n → ℝ} {p : Set Plane → Prop}
    (ordered : ∀ i j, i<j → hi i≤lo j)
    (each : ∀ i, ∃ O, p O ∧ ∃ y∈Ioo (lo i) (hi i), O∩upperAxis={axis y}) : MarkedOrbitsIn lo hi p := by
  choose O orbit y loc mark using each
  have inc : StrictMono y := fun i j ij => ((loc i).2.trans_le (ordered i j ij)).trans (loc j).1
  exact ⟨O,fun i j eq => inc.injective (axis_injective (singleton_injective
    ((mark i).symm.trans ((congrArg (·∩upperAxis) eq).trans (mark j))))),fun i => ⟨orbit i,y i,loc i,mark i⟩⟩

/-- Planar isolation together with opposite endpoint signs gives one regular
coefficient in any neighborhood and a full-dimensional neighborhood of that vector
retaining every marked ordinary window. -/
theorem ordinary_windows_of_brackets {P : ℝ[X]} {n m : ℕ} (dvd : X^2∣P) (hm : 2 ≤ m) (odd : Odd m)
    (lo hi : Fin n → ℝ) (span : ∀ i, lo i≤hi i) (ord : ∀ i j, i<j → hi i≤lo j)
    (domain : ∀ i, ∀ y∈Icc (lo i) (hi i), ∀ σ∈({(1:ℝ),-1}:Set ℝ), ∃ z, Nonempty (HalfFlight (field P 1) σ y z))
    (windows : let g := fun y => lowerHit (field P 1) 1 y-lowerHit (field P 1) (-1) y
      ∀ i, (g (lo i)<0 ∧ 0<g (hi i)) ∨ (0<g (lo i) ∧ g (hi i)<0))
    (isol : MarkedOrbitsIn lo hi (fun O => PeriodicOrbit (field P 1) O ∧ IsolatedOrbit (field P 1) O)) :
    OrdinaryWindowRealization P m lo hi := by
  refine ⟨isol,fun U near => ?_⟩
  obtain ⟨a,mem,supp,y,z,marks⟩ := regular_matches_in_windows dvd hm odd lo hi span domain windows near
  let W := P+C a*X^m
  have zero : W.eval 0=0 := ((double_zero_iff W).mp (add_monomial_double_zero dvd hm a)).1
  refine ⟨a,mem,supp,marked_of_ordered ord ?_,?_⟩
  · intro i
    obtain ⟨loc,r,l,ne⟩ := marks i
    obtain ⟨γ,_,_,axisMark,_,cycle⟩ := multiplier_of_actual_halves zero r.some l.some
    exact ⟨range γ,cycle ne,y i,loc,axisMark⟩
  · have inc : StrictMono y := fun i j ij => ((marks i).1.2.trans_le (ord i j ij)).trans (marks j).1.1
    exact open_marked_neighborhood supp (by rw [← supp,notMem_support_iff,coeff_zero_eq_eval_zero]; exact zero)
      y z lo hi (fun i => (marks i).1) inc.injective
      (fun i => (marks i).2.1.some) (fun i => (marks i).2.2.1.some) (fun i => (marks i).2.2.2)
/-- Every adjacent pair in one ordered list gives its own ordinary window on
the exact field and after simultaneous regularization of the same coefficient. -/
theorem ordinary_windows_of_alternation {P : ℝ[X]} {n m : ℕ} (dvd : X^2∣P) (hm : 2 ≤ m) (odd : Odd m)
    (h : Fin (n+1) → ℝ) (ord : StrictMono h) (pos : ∀ i, 0<h i)
    (flights : ∀ y>0, ∀ σ : ℝ, σ=1 ∨ σ= -1 → Nonempty (HalfFlight (field P 1) σ y (lowerHit (field P 1) σ y)))
    (s : ℝ) (signed : ∀ i, 0<(-1:ℝ)^i.val*(s*(lowerHit (field P 1) (-1) (h i)-lowerHit (field P 1) 1 (h i)))) :
    OrdinaryWindowRealization P m (fun i : Fin n => h i.castSucc) (fun i => h i.succ) := by
  apply ordinary_windows_of_brackets dvd hm odd _ _ (fun i => (ord (Fin.castSucc_lt_succ (i := i))).le)
    (fun i j ij => ord.monotone (show i.succ≤j.castSucc from ij))
  · intro i y hy σ side
    exact ⟨_,flights y ((pos _).trans_le hy.1) σ (by simpa only [mem_insert_iff,mem_singleton_iff] using side)⟩
  · let gap := fun y => lowerHit (field P 1) 1 y-lowerHit (field P 1) (-1) y
    exact opposite_of_signed_alternation (fun i => gap (h i)) s (by simpa only [gap,neg_sub] using signed)
  · obtain ⟨O,inj,each⟩ := isolated_cycles_of_signed_alternation dvd zero_lt_one h ord pos flights signed
    exact ⟨O,inj,fun i => ⟨⟨(each i).1,(each i).2.1⟩,(each i).2.2⟩⟩

/-- The two families keep every original adjacent pair, including when
their nearest endpoints have opposite signs. Regularization uses a single
odd coefficient in an arbitrary neighborhood of zero. -/
theorem joined_ordinary_windows {P : ℝ[X]} {m k n : ℕ} (dvd : X^2∣P) (hm : 2 ≤ m) (odd : Odd m)
    (flights : ∀ h>0, ∀ σ : ℝ, σ=1 ∨ σ= -1 → Nonempty (HalfFlight (field P 1) σ h (lowerHit (field P 1) σ h)))
    (h : Fin (k+1) → ℝ) (v : Fin (n+1) → ℝ) (ho : StrictMono h) (vo : StrictMono v)
    (hp : ∀ i, 0<h i) (vp : ∀ i, 0<v i) (sep : ∀ i j, h i<v j) (s t : ℝ)
    (sh : ∀ i, 0<(-1:ℝ)^i.val*(s*(lowerHit (field P 1) (-1) (h i)-lowerHit (field P 1) 1 (h i))))
    (sv : ∀ i, 0<(-1:ℝ)^i.val*(t*(lowerHit (field P 1) (-1) (v i)-lowerHit (field P 1) 1 (v i)))) :
    OrdinaryWindowRealization P m
      (Fin.append (fun i : Fin k => h i.castSucc) (fun j : Fin n => v j.castSucc))
      (Fin.append (fun i : Fin k => h i.succ) (fun j : Fin n => v j.succ)) := by
  let lo := Fin.append (fun i : Fin k => h i.castSucc) (fun j : Fin n => v j.castSucc)
  let hi := Fin.append (fun i : Fin k => h i.succ) (fun j : Fin n => v j.succ)
  have ord : ∀ i j, i<j → hi i≤lo j := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_)
    · refine Fin.addCases (fun j ij => ?_) (fun j _ => ?_)
      · simpa only [hi,lo,Fin.append_left] using ho.monotone (show i.succ≤j.castSucc from ij)
      · simpa only [hi,lo,Fin.append_left,Fin.append_right] using (sep i.succ j.castSucc).le
    · refine Fin.addCases (fun j ij => ?_) (fun j ij => ?_)
      · have contra : k+i.val<j.val := ij
        omega
      · simpa only [hi,lo,Fin.append_right] using vo.monotone (show i.succ≤j.castSucc from Nat.add_lt_add_iff_left.mp (show k+i.val<k+j.val from ij))
  have span : ∀ i, lo i≤hi i := Fin.addCases
    (fun i => by simpa [lo,hi] using (ho (Fin.castSucc_lt_succ (i := i))).le)
    (fun i => by simpa [lo,hi] using (vo (Fin.castSucc_lt_succ (i := i))).le)
  have positive : ∀ i, 0<lo i := Fin.addCases (fun i => by simpa [lo] using hp i.castSucc)
    (fun i => by simpa [lo] using vp i.castSucc)
  let gap := fun y => lowerHit (field P 1) 1 y-lowerHit (field P 1) (-1) y
  have windows : ∀ i, (gap (lo i)<0 ∧ 0<gap (hi i)) ∨ (0<gap (lo i) ∧ gap (hi i)<0) := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_)
    · simpa only [lo,hi,Fin.append_left] using
        opposite_of_signed_alternation (fun i => gap (h i)) s (by simpa only [gap,neg_sub] using sh) i
    · simpa only [lo,hi,Fin.append_right] using
        opposite_of_signed_alternation (fun i => gap (v i)) t (by simpa only [gap,neg_sub] using sv) i
  have domain (i) (y : ℝ) (hy : y∈Icc (lo i) (hi i)) (σ : ℝ) (side : σ∈({(1:ℝ),-1}:Set ℝ)) : ∃ low, Nonempty (HalfFlight (field P 1) σ y low) :=
    Exists.intro _ (flights y ((positive i).trans_le hy.1) σ (by simpa only [mem_insert_iff,mem_singleton_iff] using side))
  obtain ⟨A,_,a⟩ := isolated_cycles_of_signed_alternation dvd zero_lt_one h ho hp flights sh
  obtain ⟨B,_,b⟩ := isolated_cycles_of_signed_alternation dvd zero_lt_one v vo vp flights sv
  apply ordinary_windows_of_brackets dvd hm odd lo hi span ord domain windows
  apply marked_of_ordered ord
  refine Fin.addCases (fun i => ?_) (fun i => ?_)
  · exact ⟨A i,⟨(a i).1,(a i).2.1⟩,by simpa only [lo,hi,Fin.append_left] using (a i).2.2⟩
  · exact ⟨B i,⟨(b i).1,(b i).2.1⟩,by simpa only [lo,hi,Fin.append_right] using (b i).2.2⟩

/-- A simultaneous signed pair of physical hits determines the sign of
the canonical ordinary displacement by uniqueness of the true hits. -/
theorem SignedPositiveHits.ordinary_sign {P : ℝ[X]} {h so si : ℝ} (hits : SignedPositiveHits P h so si) :
    0<so*(lowerHit (field P 1) (-1) h-lowerHit (field P 1) 1 h) := by
  obtain ⟨op,om,_,_,right,left,_,_,sgn,_⟩ := hits
  rwa [lowerHit_eq left.some,lowerHit_eq right.some]

end SparseLienard
