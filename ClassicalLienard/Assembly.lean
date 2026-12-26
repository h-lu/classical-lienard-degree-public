module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.Counts
public import ClassicalLienard.Matching
public import ClassicalLienard.Exterior

@[expose] public section

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard
open scoped Topology

/-- Adjacent points of one physical sign list provide separate open intervals. -/
def Windows.of_samples {P : ℝ[X]} {s : ℕ} (h : Fin (s+1) → ℝ) (order : StrictMono h)
    (returns : ∀ i : Fin s, ∀ y ∈ Icc (h i.castSucc) (h i.succ), Bilateral P y)
    (flip : ∀ i : Fin s, displacement P (h i.castSucc) * displacement P (h i.succ) < 0) :
    Windows P s where
  lo i := h i.castSucc
  hi i := h i.succ
  span i := (order Fin.castSucc_lt_succ).le
  ordered i j ij := order.monotone (by change i.val+1 ≤ j.val; exact ij)
  flights := returns
  signs := flip

def Windows.append {P : ℝ[X]} {q s : ℕ} (U : Windows P q) (V : Windows P s)
    (separated : ∀ i j, U.hi i ≤ V.lo j) : Windows P (q+s) where
  lo := Fin.append U.lo V.lo
  hi := Fin.append U.hi V.hi
  span := Fin.addCases (fun i => by simp [U.span]) (fun j => by simp [V.span])
  flights := Fin.addCases (fun i => by simpa using U.flights i) (fun j => by simpa using V.flights j)
  signs := Fin.addCases (fun i => by simpa using U.signs i) (fun j => by simpa using V.signs j)
  ordered := Fin.addCases
    (fun i => Fin.addCases (fun j lt => by simpa using U.ordered i j lt)
      (fun j _ => by simpa using separated i j))
    (fun i => Fin.addCases (fun j lt => by
      change q+i.val < j.val at lt
      omega) (fun j lt => by simpa using V.ordered i j (by simpa using lt)))

/-- Action signs transferred to a single common upper height on each pair,
and actual bilateral returns between consecutive heights, give all its brackets. -/
theorem MatchedGaps.windows {Δ κ : ℝ} (G : MatchedGaps Δ κ) {r : ℕ} (P : ℝ → ℝ[X])
    (y right left : Fin (r+1) → ℝ) (order : StrictAnti y) (strict : ∀ i, right i ≠ left i)
    (flip : ∀ i : Fin r, (right i.castSucc-left i.castSucc)*(right i.succ-left i.succ)<0)
    (right_limit : ∀ i, Tendsto (fun R => -lowerHit (field (P R) 1) 1 (G.plus R (y i)))
      atTop (𝓝 (right i)))
    (left_limit : ∀ i, Tendsto (fun p : ℝ × ℝ => -lowerHit (field (P p.1) 1) (-1) (G.minus p.1 p.2))
      (atTop ×ˢ 𝓝 (y i-Δ)) (𝓝 (left i)))
    (returns : ∀ᶠ R in atTop, ∀ i : Fin r, ∀ h ∈ Icc (G.plus R (y i.castSucc)) (G.plus R (y i.succ)), Bilateral (P R) h) :
    ∀ᶠ R in atTop, ∃ W : Windows (P R) r, ∀ i, W.lo i=G.plus R (y i.castSucc) ∧ W.hi i=G.plus R (y i.succ) := by
  filter_upwards [G.transfer_finite P y right left order strict right_limit left_limit,returns] with R signs yes
  let h := fun i => G.plus R (y i)
  have alts (i : Fin r) : displacement (P R) (h i.castSucc)*displacement (P R) (h i.succ)<0 := by
    have same := mul_pos (signs.2 i.castSucc) (signs.2 i.succ)
    rw [mul_mul_mul_comm] at same
    exact (mul_pos_iff.mp same).resolve_left (fun e => (flip i).not_gt e.1) |>.2
  exact ⟨Windows.of_samples h signs.1 yes alts,fun _ => ⟨rfl,rfl⟩⟩

/-- A sign bracket on the compact core persists with both the same endpoints
and a real return at every intermediate height after the cap is added. -/
theorem exterior_preserves_windows {P : ℝ[X]} {m j q : ℕ} (W : Windows P q) (zero : P.eval 0=0)
    (degree : P.natDegree=m) {b c M : ℝ} {lam θ : ℝ → ℝ}
    (bound : ∀ᶠ R in atTop, |lam R| ≤ M ∧ |θ R| ≤ M) :
    ∀ᶠ R in atTop, ∃ V : Windows (exterior P m j c b R (lam R) (θ R)) q, V.lo = W.lo ∧ V.hi = W.hi := by
  let n := max (m+2) (j+4)
  let F := fun R => exterior P m j c b R (lam R) (θ R)
  let a := fun R (i : Exponent n) => (F R).coeff i
  let base := fun i : Exponent n => P.coeff i
  have conv : Tendsto a atTop (𝓝 base) := tendsto_pi_nhds.mpr (fun i => exterior_coeff_tendsto m j i c b bound)
  have eqBase : polynomial n base = P := polynomial_of_coeffs zero (by dsimp [n]; omega)
  have stable := W.persist_family zero (polynomial n) base eqBase (smooth_coefficient_field _)
  filter_upwards [conv.eventually stable] with R near
  have eq : polynomial n (a R) = F R := polynomial_of_coeffs (by simp [F,zero]) (by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    have above : P.natDegree < k := by dsimp [n] at hk; omega
    simp only [F,exterior,coeff_add,coeff_monomial_apply,coeff_eq_zero_of_natDegree_lt above,
      ite_eq_right (show j+2 ≠ k by dsimp [n] at hk; omega),
      ite_eq_right (show j+4 ≠ k by dsimp [n] at hk; omega),
      ite_eq_right (show m+2 ≠ k by dsimp [n] at hk; omega),zero_add])
  change ∃ V : Windows (F R) q, V.lo = W.lo ∧ V.hi = W.hi
  rw [← eq]
  exact near

/-- Data still required from the classical sign construction. The core and
all exterior tests belong to the same actual polynomial at a common radius R. -/
def CapBrackets (m j q s : ℕ) : Prop :=
  ∃ P : ℝ[X], P.eval 0=0 ∧ P.natDegree=m ∧ 0<P.leadingCoeff ∧ P.coeff j ≠ 0 ∧
    (∀ i, j < i → Odd i → P.coeff i=0) ∧ ∃ W : Windows P q,
    ∃ lam θ : ℝ → ℝ, ∃ M, (∀ᶠ R in atTop, |lam R| ≤ M ∧ |θ R| ≤ M) ∧
      ∃ᶠ R in atTop, lam R ≠ 0 ∧ ∃ V : Windows (exterior P m j P.leadingCoeff (P.coeff j) R (lam R) (θ R)) s,
        ∀ i j, W.hi i ≤ V.lo j

theorem openCycles_of_cap_brackets {m j q s : ℕ} (hm : 6 ≤ m) (gap : m=j+1 ∨ m=j+3)
    (data : CapBrackets m j q s) : OpenCycles (max (m+2) (j+4)) (q+s) := by
  obtain ⟨P,zero,degree,lead,_,_,W,lam,θ,M,bound,often⟩ := data
  have keep := exterior_preserves_windows (j:=j) (b:=P.coeff j) (c:=P.leadingCoeff) W zero degree bound
  obtain ⟨R,⟨ln,V,sep⟩,⟨U,_,hi⟩,rp⟩ := (often.and_eventually (keep.and (eventually_gt_atTop (0:ℝ)))).exists
  have exactDegree := exterior_degree (b:=P.coeff j) (θ:=θ R) degree hm gap lead rp ln
  exact (U.append V (fun i j => hi ▸ sep i j)).openCycles (by simpa using zero) (by omega) exactDegree.2 exactDegree.1

/-- Reduction of Theorem 1.1 to the strict physical comparisons of Sections 3–4.
The two assumptions are deliberately visible. -/
theorem mainClaim_of_cap_brackets
    (odd : ∀ t, CapBrackets (8+2*t) (7+2*t) (9+3*t) (4+4*t+2))
    (even : ∀ t, CapBrackets (10+2*t) (7+2*t) (10+3*t) (6+4*t+2)) : MainClaim := by
  apply mainClaim_of_parity_families
  · intro t
    convert openCycles_of_cap_brackets (by omega) (.inl (by omega)) (odd t) using 1 <;> omega
  · intro t
    convert openCycles_of_cap_brackets (by omega) (.inr (by omega)) (even t) using 1 <;> omega

end ClassicalLienard
