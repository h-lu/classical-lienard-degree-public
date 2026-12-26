module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.OcticSeed

@[expose] public section

noncomputable section
namespace ClassicalLienard.Octic
open Set Filter Polynomial
open scoped Topology
attribute [local irreducible] sideProfile prefixAction

def localHeight (t : ℝ) (i : Fin 8) := seedHeight t (SplitCubic.table i).y
def incomingRow (i : Fin 8) := i=0 ∨ i=3 ∨ i=6 ∨ i=7

private theorem fold_plus : foldScale 1 = SplitCubic.kPlus := by
  norm_num [foldScale,SplitCubic.kPlus]
private theorem fold_minus : foldScale (-1) = 1 := by norm_num [foldScale]

private theorem regular_rows (i : Fin 8) :
    ∀ s, s=1 ∨ s= -1 →
      ((SplitCubic.table i).y:ℝ)≠SplitCubic.lowerFold (-8*s) (foldScale s) ∧
      ((SplitCubic.table i).y:ℝ)≠SplitCubic.upperFold (-8*s) (foldScale s) := by
  obtain ⟨_,a,b,c,d,_⟩ := SplitCubic.certified_rows i
  rintro _ (rfl|rfl)
  · simpa only [mul_one,fold_plus] using And.intro a b
  · simpa only [mul_neg_one,neg_neg,fold_minus] using And.intro c d

theorem retained_row_limit (P : SeedShoulder 1) (M : SeedShoulder (-1)) (i : Fin 8) :
    Tendsto (fun t : ℝ => (P.upperAction t (localHeight t i)-M.upperAction t (localHeight t i))/(9*t^5))
      (𝓝[>] 0) (𝓝 (SplitCubic.upperDiff (SplitCubic.table i).y)) := by
  obtain ⟨a,b⟩ := regular_rows i 1 (.inl rfl)
  obtain ⟨c,d⟩ := regular_rows i (-1) (.inr rfl)
  have plus := P.upper_limit (.inl rfl) a b
  have minus := M.upper_limit (.inr rfl) c d
  have limit := (plus.sub minus).add prefix_difference_limit
  simp only [mul_one,mul_neg_one,neg_neg,fold_plus,fold_minus,
    show (-2:ℝ)+1= -1 by norm_num,show (-2:ℝ)+(-1)= -3 by norm_num,← sub_eq_add_neg] at limit
  apply limit.congr'
  filter_upwards with t
  dsimp only [localHeight]
  ring

private theorem selected_outside {i : Fin 8} (selected : incomingRow i) (s : ℝ) (side : s=1 ∨ s= -1) :
    ((SplitCubic.table i).y:ℝ)<SplitCubic.lowerFold (-8*s) (foldScale s) ∨
      SplitCubic.upperFold (-8*s) (foldScale s)<((SplitCubic.table i).y:ℝ) := by
  have ks : SplitCubic.kPlus^2=1/3 := Real.sq_sqrt (by norm_num)
  have kp : 0≤SplitCubic.kPlus := Real.sqrt_nonneg _
  have ku : SplitCubic.kPlus≤1 := by nlinarith
  have cube : SplitCubic.kPlus^3≤1 := pow_le_one₀ kp ku
  rcases side with rfl|rfl <;> rcases selected with e|e|e|e <;> subst i <;>
    norm_num [SplitCubic.table,SplitCubic.lowerFold,SplitCubic.upperFold,fold_plus,fold_minus] <;>
    first | left; linarith | right; linarith

private theorem incoming_agrees {s ξ : ℝ} (S : SeedShoulder s)
    (outside : ξ<SplitCubic.lowerFold (-8*s) (foldScale s) ∨ SplitCubic.upperFold (-8*s) (foldScale s)<ξ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), S.upperAction t (seedHeight t ξ)=S.incomingAction t (seedHeight t ξ) := by
  rcases outside with lo|hi
  · filter_upwards [eventual_below S.minimumRate lo] with t lt
    simp [SeedShoulder.upperAction,lt.not_gt]
  · filter_upwards [eventual_above S.peakRate hi] with t lt
    simp [SeedShoulder.upperAction,lt.not_gt]

private theorem level_regular {s ξ : ℝ} (S : SeedShoulder s)
    (regular : ξ≠SplitCubic.lowerFold (-8*s) (foldScale s) ∧ ξ≠SplitCubic.upperFold (-8*s) (foldScale s)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z>0, (sideProfile s t).derivative.eval z=0 →
      (sideProfile s t).eval z≠seedHeight t ξ := by
  have apart {f : ℝ → ℝ} {h : ℝ} (rate : Tendsto (fun t => (f t-(E t).eval 1)/(3*t^3)) (𝓝[>] (0:ℝ)) (𝓝 h)) (ne : ξ≠h) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), f t≠seedHeight t ξ := by
    rcases lt_or_gt_of_ne ne with lo|hi
    · exact (eventual_below rate lo).mono fun _ h => h.ne'
    · exact (eventual_above rate hi).mono fun _ h => h.ne
  filter_upwards [S.valid,apart S.peakRate regular.2,apart S.minimumRate regular.1] with t g p q z zp crit
  rcases (g.2.2.2.2.2.1 z zp).mp crit with rfl|rfl
  · exact p
  · exact q

theorem high_retained_limit (P : SeedShoulder 1) (M : SeedShoulder (-1)) :
    Tendsto (fun t : ℝ => (P.incomingAction t 33-M.incomingAction t 33)/t^2)
      (𝓝[>] 0) (𝓝 (3888:ℝ)) := by
  have total := (high_largest_comparison.sub (deletion_lower_order P.deletionRate)).add (deletion_lower_order M.deletionRate)
  simp only [sub_zero,add_zero] at total
  apply total.congr'
  filter_upwards [P.rawMinimum.eventually_lt_const (by norm_num : (3/32:ℝ)<33),
    M.rawMinimum.eventually_lt_const (by norm_num : (3/32:ℝ)<33)] with t p m
  simp only [SeedShoulder.incomingAction,p,m,ite_true]
  ring

private theorem table_order : StrictMono fun i : Fin 8 => (SplitCubic.table i).y := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i <;> norm_num [SplitCubic.table]

structure SeedSignLists (P : SeedShoulder 1) (M : SeedShoulder (-1)) (t : ℝ) : Prop where
  increasing : StrictMono (localHeight t)
  heights : ∀ i, 0<localHeight t i ∧ localHeight t i<33
  regular : ∀ i s, s=1 ∨ s= -1 → ∀ z>0, (sideProfile s t).derivative.eval z=0 →
    (sideProfile s t).eval z≠localHeight t i
  high : ∀ s, s=1 ∨ s= -1 → ∀ z>0, (sideProfile s t).derivative.eval z=0 → (sideProfile s t).eval z<33
  upper : ∀ i, 0<(-1:ℝ)^i.val*(P.upperAction t (localHeight t i)-M.upperAction t (localHeight t i))
  upperHigh : M.upperAction t 33<P.upperAction t 33
  incoming : ∀ i, incomingRow i → 0< -((-1:ℝ)^i.val)*(M.incomingAction t (localHeight t i)-P.incomingAction t (localHeight t i))
  incomingHigh : M.incomingAction t 33<P.incomingAction t 33
  negative : ∀ᶠ w : ℝ in atTop, SparseLienard.radialMass (E t+oddPart t).eval (-w) <
    SparseLienard.radialMass (E t-oddPart t).eval (-w)

/-- All nine upper, five positive-incoming and the negative-incoming
tests for exactly the same original octic profiles and fold landings. -/
theorem simultaneous_seed_lists (P : SeedShoulder 1) (M : SeedShoulder (-1)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), SeedSignLists P M t := by
  have row (i : Fin 8) : ∀ᶠ t in 𝓝[>] (0:ℝ),
      0<(-1:ℝ)^i.val*(P.upperAction t (localHeight t i)-M.upperAction t (localHeight t i)) := by
    have limit := (retained_row_limit P M i).const_mul ((-1:ℝ)^i.val)
    filter_upwards [limit.eventually_const_lt (SplitCubic.signed_rows i),self_mem_nhdsWithin] with t h ht
    have tp : 0<t := ht
    rw [← mul_div_assoc] at h
    exact (div_pos_iff_of_pos_right (by positivity : 0<9*t^5)).mp h
  have matchRow (i : Fin 8) : ∀ᶠ t in 𝓝[>] (0:ℝ), incomingRow i →
      M.upperAction t (localHeight t i)=M.incomingAction t (localHeight t i) ∧
      P.upperAction t (localHeight t i)=P.incomingAction t (localHeight t i) := by
    by_cases sel : incomingRow i
    · exact ((incoming_agrees M (selected_outside sel (-1) (.inr rfl))).and
        (incoming_agrees P (selected_outside sel 1 (.inl rfl)))).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (sel h).elim
  have heights (i : Fin 8) : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<localHeight t i ∧ localHeight t i<33 := by
    have l := (height_limit (SplitCubic.table i).y).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
    exact (l.eventually_const_lt (by norm_num : (0:ℝ)<3/32)).and (l.eventually_lt_const (by norm_num : (3/32:ℝ)<33))
  have high {s : ℝ} (S : SeedShoulder s) : ∀ᶠ t in 𝓝[>] (0:ℝ),
      S.upperAction t 33=S.incomingAction t 33 ∧
      ∀ z>0, (sideProfile s t).derivative.eval z=0 → (sideProfile s t).eval z<33 := by
    filter_upwards [S.valid,S.rawMinimum.eventually_lt_const (by norm_num : (3/32:ℝ)<33),
      S.rawPeak.eventually_lt_const (by norm_num : (3/32:ℝ)<33)] with t g m p
    refine ⟨by simp [SeedShoulder.upperAction,p.not_gt],?_⟩
    intro z zp crit
    rcases (g.2.2.2.2.2.1 z zp).mp crit with rfl|rfl
    · exact p
    · exact m
  filter_upwards [Filter.eventually_all.mpr row,Filter.eventually_all.mpr matchRow,Filter.eventually_all.mpr heights,
    Filter.eventually_all.mpr (fun i => level_regular P (regular_rows i 1 (.inl rfl))),
    Filter.eventually_all.mpr (fun i => level_regular M (regular_rows i (-1) (.inr rfl))),
    high P,high M,(high_retained_limit P M).eventually_const_lt (by norm_num : (0:ℝ)<3888),
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/15)).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with t u agree h posReg negReg p m cmp small ht
  have tp : 0<t := ht
  have hi := sub_pos.mp ((div_pos_iff_of_pos_right (sq_pos_of_pos tp)).mp cmp)
  refine ⟨?_,h,?_,?_,u,by rwa [p.1,m.1],?_,hi,large_depth tp small⟩
  · intro i j ij
    have lt : ((SplitCubic.table i).y:ℝ)<(SplitCubic.table j).y := by exact_mod_cast table_order ij
    exact add_lt_add_right (mul_lt_mul_of_pos_left lt (by positivity : 0<3*t^3)) _
  · rintro i _ (rfl|rfl)
    · exact posReg i
    · exact negReg i
  · rintro _ (rfl|rfl)
    · exact p.2
    · exact m.2
  · intro i sel
    obtain ⟨a,b⟩ := agree i sel
    rw [← a,← b,neg_mul,← mul_neg,neg_sub]
    exact u i

end ClassicalLienard.Octic

