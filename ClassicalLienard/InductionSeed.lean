module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.CoreInduction
public import ClassicalLienard.SeedWindows
import all ClassicalLienard.SeedReference
import all ClassicalLienard.SeedIncoming
import all ClassicalLienard.SeedWindows

public section

noncomputable section
namespace ClassicalLienard.Octic
open Set Filter Polynomial SparseLienard
open scoped Topology
open private physical_inputs from ClassicalLienard.SeedReference
open private profile_sides single_rate from ClassicalLienard.SeedIncoming
open private strict_snoc full_upper_rate from ClassicalLienard.SeedWindows

private theorem side_degrees {η s : ℝ} {A : SeedShoulder 1} {B : SeedShoulder (-1)} (S : BalancedSeed η A B) :
    (sideProfile s (√η)).natDegree=8 ∧ (sideProfile s (√η)).leadingCoeff=9/32 := by
  obtain ⟨ed,ec,od,_⟩ := S.degrees
  have low : (C s*oddPart (√η)).natDegree<(E (√η)).natDegree := by
    have le := natDegree_C_mul_le s (oddPart (√η)); omega
  exact ⟨(natDegree_add_eq_left_of_natDegree_lt low).trans ed,by
    rw [sideProfile,leadingCoeff_add_of_degree_lt' (degree_lt_degree low),leadingCoeff,ed,ec]⟩

private theorem seed_costs {η s Y : ℝ} {A : SeedShoulder 1} {B : SeedShoulder (-1)} {U : SeedShoulder s}
    (S : BalancedSeed η A B) (side : s=1 ∨ s= -1)
    (W : SingleWell (sideProfile s (√η)) (U.landing (√η)) (U.peak (√η)) (U.minimum (√η)))
    (yp : 0<Y) (yt : Y<34) (reg : RegularLevel (sideProfile s (√η)) Y) :
    let Q := sideProfile s (√η)
    FirstCrossing Q 1 Y (firstEntry Q Y) ∧ positiveCost false Q Y=U.upperAction (√η) Y ∧
      positiveCost true Q Y=U.incomingAction (√η) Y := by
  intro Q
  obtain ⟨z,d,degree,top,_,_⟩ := physical_inputs S
  let P := E (√η)+oddPart (√η)
  change P.natDegree=8 at degree
  have dc := side_degrees (s:=s) S
  have grow := Q.tendsto_atTop_of_leadingCoeff_nonneg (natDegree_pos_iff_degree_pos.mp (by change 0<(sideProfile s (√η)).natDegree; omega)) (by rw [show Q=sideProfile s (√η) from rfl,dc.2]; norm_num)
  have first := reg.first (side_germ s (√η)).1 grow yp
  have critical (x : ℝ) (xp : 0<x) (dx : Q.derivative.eval x=0) : Q.eval x<34 := (S.signs.high s side x xp dx).trans (by norm_num)
  have regular (x : ℝ) (xp : 0<x) (dx : Q.derivative.eval x=0) : Q.eval x≠Y := fun e => reg x xp e dx
  have rates := core_intrinsic_rates (P:=P) z d (by omega) (degree ▸ by decide +kernel) top S.parameter side yp yt
    (profile_sides S side) first critical
  have qp := (W.radii.1.trans W.radii.2.1).trans W.radii.2.2
  have regQ := (regular _ qp ((W.critical _ qp).mpr (.inr rfl))).symm
  let : Nonempty (Icc (-1:ℝ) 0) := ⟨⟨0,by norm_num⟩⟩
  let : coreFilter.NeBot := comap_fst_neBot
  exact ⟨first,tendsto_nhds_unique rates.1 (full_upper_rate S side W yp yt regular),
    tendsto_nhds_unique rates.2 (single_rate S side W yp yt regQ)⟩

private def incomingIndex : Fin 4 → Fin 8 := ![0,3,6,7]

private theorem incomingIndex_order : StrictMono incomingIndex := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i; fin_cases i <;> decide +kernel

/-- The common seed for all three lists in the induction. Heights 33
and 34 retain their roles as the last test and reference, respectively. -/
theorem induction_seed : Nonempty (CoreStage 0) := by
  obtain ⟨A,B,good⟩ := balanced_octic_seed
  obtain ⟨η,S⟩ := good.exists
  let t := √η
  let P := sideProfile 1 t
  let M := sideProfile (-1) t
  let u := Fin.snoc (α:=fun _ => ℝ) (localHeight t) 33
  let inc := Fin.snoc (α:=fun _ => ℝ) (fun i => localHeight t (incomingIndex i)) 33
  have pr : P=E t+oddPart t := by simp [P,sideProfile]
  have mr : M=E t-oddPart t := by simp [M,sideProfile,sub_eq_add_neg]
  have loc (s : ℝ) (side : s=1 ∨ s= -1) (i : Fin 8) : RegularLevel (sideProfile s t) (localHeight t i) :=
    fun x xp eq dx => S.signs.regular i s side x xp dx eq
  have high (s : ℝ) (side : s=1 ∨ s= -1) : RegularLevel (sideProfile s t) 33 :=
    fun x xp eq dx => (S.signs.high s side x xp dx).ne eq
  have readAt (i : Fin 9) :
      0<u i ∧ FirstCrossing P 1 (u i) (firstEntry P (u i)) ∧ FirstCrossing M 1 (u i) (firstEntry M (u i)) ∧
      positiveCost false P (u i)=A.upperAction t (u i) ∧ positiveCost false M (u i)=B.upperAction t (u i) ∧
      positiveCost true P (u i)=A.incomingAction t (u i) ∧ positiveCost true M (u i)=B.incomingAction t (u i) := by
    have safe : 0<u i ∧ u i<34 ∧ RegularLevel P (u i) ∧ RegularLevel M (u i) := by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [u,Fin.snoc_last]; exact ⟨by norm_num,by norm_num,high _ (.inl rfl),high _ (.inr rfl)⟩
      · simp only [u,Fin.snoc_castSucc]; exact ⟨(S.signs.heights j).1,((S.signs.heights j).2.trans (by norm_num)),loc _ (.inl rfl) j,loc _ (.inr rfl) j⟩
    obtain ⟨cp,up,ip⟩ := seed_costs S (.inl rfl) S.plusWell safe.1 safe.2.1 safe.2.2.1
    obtain ⟨cm,um,im⟩ := seed_costs S (.inr rfl) S.minusWell safe.1 safe.2.1 safe.2.2.2
    exact ⟨safe.1,cp,cm,up,um,ip,im⟩
  have upper : PositiveMarks P M false u := by
    refine ⟨strict_snoc S.signs.increasing (fun j => (S.signs.heights j).2),fun i => (readAt i).1,
      fun i => (readAt i).2.1,fun i => (readAt i).2.2.1,?_⟩
    intro i; rw [(readAt i).2.2.2.1,(readAt i).2.2.2.2.1]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [u,Fin.snoc_last,Fin.val_last]; norm_num; exact S.signs.upperHigh
    · simpa only [u,Fin.snoc_castSucc,Fin.val_castSucc] using S.signs.upper j
  let ix : Fin 5 → Fin 9 := Fin.lastCases (Fin.last 8) (fun j => (incomingIndex j).castSucc)
  have equal (i : Fin 5) : inc i=u (ix i) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [inc,u,ix,Fin.lastCases_last,Fin.snoc_last]
    · simp only [inc,u,ix,Fin.lastCases_castSucc,Fin.snoc_castSucc]
  have incoming : PositiveMarks P M true inc := by
    refine ⟨strict_snoc (S.signs.increasing.comp incomingIndex_order) (fun j => (S.signs.heights _).2),
      fun i => equal i ▸ (readAt (ix i)).1,fun i => equal i ▸ (readAt (ix i)).2.1,
      fun i => equal i ▸ (readAt (ix i)).2.2.1,?_⟩
    intro i
    rw [equal,(readAt (ix i)).2.2.2.2.2.1,(readAt (ix i)).2.2.2.2.2.2]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [ix,Fin.lastCases_last,u,Fin.snoc_last,Fin.val_last]; norm_num; exact S.signs.incomingHigh
    · have row : incomingRow (incomingIndex j) := by fin_cases j <;> norm_num [incomingIndex,incomingRow]
      have power : (-1:ℝ)^(incomingIndex j).val=(-1:ℝ)^j.val := by fin_cases j <;> norm_num [incomingIndex]
      have test := S.signs.incoming (incomingIndex j) row
      rw [power] at test
      simp only [ix,Fin.lastCases_castSucc,u,Fin.snoc_castSucc,Fin.val_castSucc]
      linarith only [test]
  obtain ⟨w,sign,wp⟩ := (S.signs.negative.and (eventually_gt_atTop (0:ℝ))).exists
  have depth : NegativeMarks P M (fun _ : Fin 1 => w) := by
    refine ⟨(fun i j h => (h.ne (Subsingleton.elim i j)).elim),fun _ => wp,?_⟩
    intro i; fin_cases i; simp only [pow_zero,neg_one_mul,neg_sub,pr,mr]
    exact sub_pos.mpr sign
  obtain ⟨z,d,degree,lead,positive,⟨G⟩⟩ := physical_inputs S
  have reflect (x : ℝ) : M.eval x=P.eval (-x) := by rw [pr]; simpa only [neg_one_mul] using profile_sides S (.inr rfl) x
  have odd : 0<P.coeff 7 := by
    have evenCoe : (E t).coeff 7=0 := by simp only [E,coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow]; norm_num
    simpa only [pr,coeff_add,evenCoe,zero_add] using S.degrees.2.2.2
  exact ⟨{
    P:=P,M:=M,η:=η,parameter:=S.parameter,germ:=pr ▸ G,reflect:=reflect,axis:=pr ▸ z,slope:=pr ▸ d,
    quadratic:=by rw [show P.coeff 2=t^2 from (side_germ 1 t).2.2]; exact sq_pos_of_pos (Real.sqrt_pos.mpr S.parameter),
    degree:=(side_degrees (s:=1) S).1,leftDegree:=(side_degrees (s:= -1) S).1,leading:=pr ▸ lead,
    same:=(side_degrees (s:= -1) S).2.trans (side_degrees (s:=1) S).2.symm,highestOdd:=by simpa using odd,
    positive:=pr ▸ positive,upper:=u,incoming:=inc,depth:=_,upperMarks:=upper,incomingMarks:=incoming,depthMarks:=depth }⟩

end ClassicalLienard.Octic

namespace ClassicalLienard

/-- All three alternating lists, on one polynomial of the required
degree, for each natural number of insertions. -/
theorem core_stages (t : ℕ) : Nonempty (CoreStage t) := by
  induction t with
  | zero => exact Octic.induction_seed
  | succ t prev => obtain ⟨S⟩ := prev; exact S.step

end ClassicalLienard

