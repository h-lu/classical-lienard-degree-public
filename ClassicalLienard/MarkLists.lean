module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.InsertionGeometry
public import ClassicalLienard.IntrinsicTransfer

@[expose] public section

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard
open scoped Topology

def positiveCost (incoming : Bool) (P : ℝ[X]) (Y : ℝ) :=
  if incoming then incomingCost P P.derivative.divX Y else upperCostAt P P.derivative.divX Y

/-- Both lists are stored in the physical P-minus-M orientation. The
paper reads the positive incoming list with the opposite orientation. -/
structure PositiveMarks (P M : ℝ[X]) (incoming : Bool) {n : ℕ} (Y : Fin n → ℝ) : Prop where
  increasing : StrictMono Y
  positive : ∀ i, 0<Y i
  right : ∀ i, FirstCrossing P 1 (Y i) (firstEntry P (Y i))
  left : ∀ i, FirstCrossing M 1 (Y i) (firstEntry M (Y i))
  signs : ∀ i, 0<(-1:ℝ)^i.val*(positiveCost incoming P (Y i)-positiveCost incoming M (Y i))

structure NegativeMarks (P M : ℝ[X]) {n : ℕ} (w : Fin n → ℝ) : Prop where
  increasing : StrictMono w
  positive : ∀ i, 0<w i
  signs : ∀ i, 0< -((-1:ℝ)^i.val)*(radialMass P.eval (-w i)-radialMass M.eval (-w i))

theorem strict_append {n k : ℕ} {u : Fin n → ℝ} {v : Fin k → ℝ} (a : StrictMono u)
    (b : StrictMono v) (sep : ∀ i j, u i<v j) : StrictMono (Fin.append u v) := by
  suffices ∀ i j : Fin (n+k), i<j → Fin.append u v i<Fin.append u v j from fun _ _ h => this _ _ h
  refine Fin.addCases (fun i => ?_) (fun i => ?_)
  · refine Fin.addCases (fun j h => ?_) (fun j _ => ?_)
    · simpa only [Fin.append_left] using a (show i<j from h)
    · simpa only [Fin.append_left,Fin.append_right] using sep i j
  · refine Fin.addCases (fun j h => ?_) (fun j h => ?_)
    · have impossible : n+i.val<j.val := h
      omega
    · simpa only [Fin.append_right] using b (show i<j from Nat.add_lt_add_iff_left.mp (show n+i.val<n+j.val from h))

private theorem model_height_order {m : ℕ} {a : ℝ} (W : Well.Reversal m a) : StrictMono W.heights := by
  have first := W.levels.2.1.trans (W.levels.2.2.1.trans W.levels.2.2.2.1)
  have last := W.levels.2.2.2.2
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i <;> first | exact first | exact last

theorem PositiveMarks.insertWell {P M : ℝ[X]} {m n : ℕ} (pd : P.natDegree=m) (md : M.natDegree=m)
    (hm : 2 < m) (lead : 0<P.leadingCoeff) (same : M.leadingCoeff=P.leadingCoeff) (pz : P.eval 0=0) (mz : M.eval 0=0)
    (ps : P.derivative.eval 0=0) (ms : M.derivative.eval 0=0) {a β : ℝ} (ap : 0<a) (small : a<2)
    (unit : β=1 ∨ β= -1) (W : Well.Reversal m a) {incoming : Bool} {Y : Fin n → ℝ}
    (old : PositiveMarks P M incoming Y) (par : (-1:ℝ)^n= -β) :
    ∀ᶠ R : ℝ in atTop, let c := P.leadingCoeff
      PositiveMarks (Well.insert P m c (-β*a) R) (Well.insert M m c (β*a) R) incoming
        (Fin.append Y (fun i => c*R^m*W.heights i)) := by
  obtain ⟨B,cap⟩ := (finite_range Y).bddAbove
  have newRows := Well.insert_new_positive_list pd md hm lead same pz mz ap small unit W B
  have sp : -β*a=a ∨ -β*a= -a := by rcases unit with rfl|rfl <;> simp
  have sm : β*a=a ∨ β*a= -a := by rcases unit with rfl|rfl <;> simp
  let U := fun R => Well.insert P m P.leadingCoeff (-β*a) R
  let V := fun R => Well.insert M m P.leadingCoeff (β*a) R
  have rows (i : Fin n) : ∀ᶠ R : ℝ in atTop,
      FirstCrossing (U R) 1 (Y i) (firstEntry (U R) (Y i)) ∧ FirstCrossing (V R) 1 (Y i) (firstEntry (V R) (Y i)) ∧
      0<(-1:ℝ)^i.val*(positiveCost incoming (U R) (Y i)-positiveCost incoming (V R) (Y i)) := by
    have p := Well.insert_cost_limits (g:=P.derivative.divX) pd hm lead pz ap small sp (old.positive i) ⟨_,old.right i⟩
    have leftLimits := Well.insert_cost_limits (g:=M.derivative.divX) md hm (same ▸ lead) mz ap small sm (old.positive i) ⟨_,old.left i⟩
    simp only [same] at leftLimits
    have wp := Well.insert_weight (P:=P) (by omega : 1 ≤ m) ps
    have wm := Well.insert_weight (P:=M) (by omega : 1 ≤ m) ms
    refine p.1.and (leftLimits.1.and ?_)
    dsimp only [positiveCost,U,V]
    simp only [wp,wm]
    cases incoming
    · exact ((p.2.1.sub leftLimits.2.1).const_mul ((-1:ℝ)^i.val)).eventually_const_lt (old.signs i)
    · exact ((p.2.2.sub leftLimits.2.2).const_mul ((-1:ℝ)^i.val)).eventually_const_lt (old.signs i)
  filter_upwards [eventually_all.mpr rows,newRows,eventually_gt_atTop (0:ℝ)] with R prior fresh rp
  dsimp only
  let H := P.leadingCoeff*R^m
  have hp : 0<H := mul_pos lead (pow_pos rp m)
  let heights := fun i => H*W.heights i
  have sep (i : Fin n) (j : Fin 3) : Y i<heights j := (cap (mem_range_self i)).trans_lt (fresh j).1
  have points (i : Fin (n+3)) :
      let h := Fin.append Y heights i
      FirstCrossing (U R) 1 h (firstEntry (U R) h) ∧ FirstCrossing (V R) 1 h (firstEntry (V R) h) ∧
      0<(-1:ℝ)^i.val*(positiveCost incoming (U R) h-positiveCost incoming (V R) h) := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left,Fin.val_castAdd] using prior j
    · rw [Fin.append_right,Fin.val_natAdd,pow_add,par]
      obtain ⟨_,crossU,crossV,up,inc⟩ := fresh j
      refine ⟨crossU,crossV,?_⟩
      cases incoming
      · exact up
      · change 0< -β*(-1:ℝ)^j.val*(incomingCost (U R) (U R).derivative.divX (heights j)-incomingCost (V R) (V R).derivative.divX (heights j))
        change 0<β*(-1:ℝ)^j.val*(incomingCost (V R) (V R).derivative.divX (heights j)-incomingCost (U R) (U R).derivative.divX (heights j)) at inc
        linarith only [inc]
  refine ⟨strict_append old.increasing (fun _ _ lt => mul_lt_mul_of_pos_left (model_height_order W lt) hp) sep,
    Fin.addCases (fun i => by simpa using old.positive i) (fun j => by simpa using mul_pos hp (W.height_pos j)),
    fun i => (points i).1,fun i => (points i).2.1,fun i => (points i).2.2⟩

theorem NegativeMarks.insertWell {P M : ℝ[X]} {m n : ℕ} (pd : P.natDegree=m) (md : M.natDegree=m)
    (hm : 2 < m) (lead : 0<P.leadingCoeff) (same : M.leadingCoeff=P.leadingCoeff)
    (pf : ∀ z≥0, 0≤P.eval z) (mf : ∀ z≥0, 0≤M.eval z) {a β : ℝ} (ap : 0<a) (small : a<2)
    (unit : β=1 ∨ β= -1) {w : Fin n → ℝ} (old : NegativeMarks P M w) (par : -((-1:ℝ)^n)=β) :
    ∀ᶠ R : ℝ in atTop, let c := P.leadingCoeff
      NegativeMarks (Well.insert P m c (-β*a) R) (Well.insert M m c (β*a) R)
        (Fin.snoc (α:=fun _ => ℝ) w (c*R^m)) := by
  have ne (i : Fin n) : radialMass P.eval (-w i)≠radialMass M.eval (-w i) :=
    sub_ne_zero.mp ((mul_ne_zero_iff.mp (old.signs i).ne').2)
  have samples := Well.insert_negative_list pd md hm lead same pf mf ap small unit w old.positive ne
  filter_upwards [samples,eventually_gt_atTop (0:ℝ)] with R out rp
  dsimp only
  have hp := mul_pos lead (pow_pos rp m)
  have ord (i : Fin n) := (out.2 i).1
  have rising : StrictMono (Fin.snoc (α:=fun _ => ℝ) w (P.leadingCoeff*R^m)) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i; by_cases last : i.val+1=n
    · have e : i.succ=Fin.last n := Fin.ext last
      simpa [e] using ord i
    · let j : Fin n := ⟨i.val+1,by omega⟩
      have e : i.succ=j.castSucc := Fin.ext rfl
      simp only [e,Fin.snoc_castSucc]
      exact old.increasing (show i<j from Nat.lt_succ_self _)
  refine ⟨rising,Fin.lastCases (by simpa using hp) (fun i => by simpa using old.positive i),?_⟩
  apply Fin.lastCases
  · simpa only [Fin.snoc_last,Fin.val_last,par] using out.1
  · intro i
    simp only [Fin.snoc_castSucc,Fin.val_castSucc]
    have good := mul_pos (old.signs i) (out.2 i).2
    have algebra (a b c : ℝ) : a*b*(b*c)=(a*c)*b^2 := by ring
    rw [algebra] at good
    exact pos_of_mul_pos_left good (sq_nonneg _)

end ClassicalLienard

