module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.Assembly
public import ClassicalLienard.Detuning

@[expose] public section

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard SignType
open scoped Topology

/-- Last exterior interval, after both references have matched and
before their common linear tilt. -/
structure ClosingWindow (P : ℝ[X]) where
  lo : ℝ
  hi : ℝ
  span : lo<hi
  flights : ∀ y∈Icc lo hi, Bilateral P y
  strict : displacement P lo≠0
  closed : displacement P hi=0

/-- All earlier inner and outer brackets survive the tilt that closes
the count at the common reference. The sign of the last direct test
chooses the side of zero for this single tilt. -/
theorem ClosingWindow.openCycles {P : ℝ[X]} {n k : ℕ} (C : ClosingWindow P) (W : Windows P k)
    (order : ∀ i, W.hi i≤C.lo) (zero : P.eval 0=0) (hn : 2≤n)
    (degree : P.natDegree=n) (top : P.coeff n≠0) : OpenCycles n (k+1) := by
  let d := displacement P C.lo
  have r := detune_references zero (r:=1) (s:=1) (fun _ => C.hi) (fun _ => C.lo)
    (fun _ => C.flights _ (right_mem_Icc.mpr C.span.le)) (fun _ => C.closed)
    (fun _ => C.flights _ (left_mem_Icc.mpr C.span.le)) (fun _ => C.strict)
  have all : ∀ᶠ a in 𝓝 (0:ℝ), ∀ y∈Icc C.lo C.hi, Bilateral (tilt P a) y := by
    have side {σ : ℝ} (s : σ∈({(1:ℝ),-1} : Set ℝ)) (sn : σ≠0) := compact_flight_neighborhood
      (tilt P) 1 (affine_field_smooth P X 1) 0 (by simpa using zero) (isCompact_Icc (a:=C.lo) (b:=C.hi)) sn
      (fun y hy => by simpa only [tilt_zero] using C.flights y hy σ s)
    filter_upwards [side (σ:=1) (by simp) one_ne_zero,side (σ:= -1) (by simp) (by norm_num)] with a right left y hy σ s
    rcases s with e|e
    · exact e ▸ right y hy
    · change σ= -1 at e; exact e ▸ left y hy
  have tends : Tendsto (fun u : ℝ => d*u) (𝓝[>] 0) (𝓝 0) := by
    simpa only [id_eq,mul_zero] using (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 (0:ℝ))).const_mul d
  obtain ⟨u,⟨⟨refs,old⟩,returns,V,_,vhi⟩,up⟩ := ((tends.eventually (r.and (all.and (W.persist_tilt zero)))).and self_mem_nhdsWithin).exists
  have sg := (refs 0).2
  have keep := (old 0).2
  have pos : 0<u := up
  have flip : displacement (tilt P (d*u)) C.lo*displacement (tilt P (d*u)) C.hi<0 := by
    rcases lt_or_gt_of_ne C.strict with neg|positive
    · have a : 0< -(d*u) := neg_pos.mpr (mul_neg_of_neg_of_pos neg pos)
      rw [sign_pos a] at sg
      exact mul_neg_of_neg_of_pos (neg_of_mul_pos_right keep neg.le) (sign_eq_one_iff.mp sg)
    · have a : -(d*u)<0 := neg_neg_of_pos (mul_pos positive pos)
      rw [sign_neg a] at sg
      exact mul_neg_of_pos_of_neg (pos_of_mul_pos_right keep positive.le) (sign_eq_neg_one_iff.mp sg)
  let finish : Windows (tilt P (d*u)) 1 :=
    { lo := fun _ => C.lo, hi := fun _ => C.hi, span := fun _ => C.span.le,
      ordered := fun i j lt => by omega, flights := fun _ => returns, signs := fun _ => flip }
  exact (V.append finish (fun i _ => vhi ▸ order i)).openCycles (by simpa using zero) hn
    ((tilt_degree (degree ▸ hn) (d*u)).trans degree) (by rwa [tilt_coeff (by omega : n≠1)])

/-- The cap must produce the direct sample and common closed reference
in the literal exterior polynomial. Its final tilt may depend on R. -/
def MatchedCapBrackets (m j q s : ℕ) : Prop :=
  ∃ P : ℝ[X], P.eval 0=0 ∧ P.natDegree=m ∧ 0<P.leadingCoeff ∧ P.coeff j≠0 ∧
    (∀ i, j < i → Odd i → P.coeff i=0) ∧ ∃ W : Windows P q,
    ∃ lam θ : ℝ → ℝ, ∃ M, (∀ᶠ R in atTop, |lam R|≤M ∧ |θ R|≤M) ∧
      ∃ᶠ R in atTop, lam R≠0 ∧
        let F := exterior P m j P.leadingCoeff (P.coeff j) R (lam R) (θ R)
        ∃ V : Windows F s, ∃ C : ClosingWindow F, (∀ i j, W.hi i≤V.lo j) ∧
          (∀ i, W.hi i≤C.lo) ∧ (∀ j, V.hi j≤C.lo)

theorem openCycles_of_matched_cap {m j q s : ℕ} (hm : 6 ≤ m) (gap : m=j+1 ∨ m=j+3)
    (data : MatchedCapBrackets m j q s) : OpenCycles (max (m+2) (j+4)) (q+s+1) := by
  obtain ⟨P,zero,degree,lead,_,_,W,lam,θ,M,bound,marks⟩ := data
  have keep := exterior_preserves_windows (j:=j) (b:=P.coeff j) (c:=P.leadingCoeff) W zero degree bound
  obtain ⟨R,⟨ln,V,C,apart,inner,outer⟩,⟨U,_,hi⟩,rp⟩ := (marks.and_eventually (keep.and (eventually_gt_atTop (0:ℝ)))).exists
  have ex := exterior_degree (b:=P.coeff j) (θ:=θ R) degree hm gap lead rp ln
  apply C.openCycles (U.append V (fun i j => hi ▸ apart i j)) _ (by simpa using zero) (by omega) ex.2 ex.1
  exact Fin.addCases (fun i => by simpa [Windows.append,hi] using inner i) (fun j => by simpa [Windows.append] using outer j)

theorem mainClaim_of_matched_caps
    (odd : ∀ t, MatchedCapBrackets (8+2*t) (7+2*t) (9+3*t) (4+4*t+1))
    (even : ∀ t, MatchedCapBrackets (10+2*t) (7+2*t) (10+3*t) (6+4*t+1)) : MainClaim := by
  apply mainClaim_of_parity_families
  · intro t; convert openCycles_of_matched_cap (by omega) (.inl (by omega)) (odd t) using 1 <;> omega
  · intro t; convert openCycles_of_matched_cap (by omega) (.inr (by omega)) (even t) using 1 <;> omega

end ClassicalLienard
