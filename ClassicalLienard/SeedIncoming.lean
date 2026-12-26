module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.RetainedIncoming
public import ClassicalLienard.SeedReference
import all ClassicalLienard.SeedReference

public section

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard
open scoped Topology

/-- Exponential rates give a strict comparison of the actual signed gaps. -/
theorem compare_gap_rates {ι : Type*} {l : Filter ι} {ε f g : ι → ℝ} {J K s : ℝ}
    (pos : ∀ᶠ i in l, 0<ε i ∧ 0<f i ∧ 0<g i)
    (F : Tendsto (fun i => -ε i*Real.log (f i)) l (𝓝 J))
    (G : Tendsto (fun i => -ε i*Real.log (g i)) l (𝓝 K)) (strict : 0<s*(K-J)) :
    ∀ᶠ i in l, 0<s*(f i-g i) := by
  rcases mul_pos_iff.mp strict with ⟨sp,up⟩|⟨sn,dn⟩
  · filter_upwards [pos,F.eventually_lt G (sub_pos.mp up)] with i h hit
    have order : Real.log (g i)<Real.log (f i) := lt_of_not_ge (fun wrong => hit.not_ge (mul_le_mul_of_nonpos_left wrong (neg_nonpos.mpr h.1.le)))
    exact mul_pos sp (sub_pos.mpr ((Real.log_lt_log_iff h.2.2 h.2.1).mp order))
  · filter_upwards [pos,G.eventually_lt F (sub_neg.mp dn)] with i h hit
    have order : Real.log (f i)<Real.log (g i) := lt_of_not_ge (fun wrong => hit.not_ge (mul_le_mul_of_nonpos_left wrong (neg_nonpos.mpr h.1.le)))
    exact mul_pos_of_neg_of_neg sn (sub_neg.mpr ((Real.log_lt_log_iff h.2.1 h.2.2).mp order))

namespace Octic
open private physical_inputs from ClassicalLienard.SeedReference

private theorem profile_sides {η : ℝ} {A : SeedShoulder 1} {B : SeedShoulder (-1)} (S : BalancedSeed η A B)
    {s : ℝ} (side : s=1 ∨ s= -1) (x : ℝ) :
    (sideProfile s (√η)).eval x=(E (√η)+oddPart (√η)).eval (s*x) := by
  obtain ⟨ev,od⟩ := S.parity x
  rcases side with rfl|rfl <;> simp [sideProfile,ev,od]

private theorem single_rate {η s Y : ℝ} {S : SeedShoulder s} {A : SeedShoulder 1} {B : SeedShoulder (-1)}
    (base : BalancedSeed η A B) (side : s=1 ∨ s= -1)
    (W : SingleWell (sideProfile s (√η)) (S.landing (√η)) (S.peak (√η)) (S.minimum (√η)))
    (yp : 0<Y) (before : Y<34) (reg : Y≠(sideProfile s (√η)).eval (S.minimum (√η))) :
    Tendsto (fun p : CoreParameter => -strength η p.1*Real.log (physicalIncomingGap (E (√η)+oddPart (√η)) η s 34 Y p))
      coreFilter (𝓝 (S.incomingAction (√η) Y)) := by
  obtain ⟨z,d,deg,top,_,_⟩ := physical_inputs base
  let P := E (√η)+oddPart (√η)
  let Q := sideProfile s (√η)
  change P.natDegree=8 at deg
  have par : Even P.natDegree := deg ▸ by decide +kernel
  obtain ⟨K,big⟩ := even_polynomial_tail (P:=P) rfl par top side
  have grow : Tendsto Q.eval atTop atTop := by
    rw [funext (profile_sides base side)]
    exact tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨K,big⟩)
      ((tendsto_rpow_atTop (by exact_mod_cast (by omega : 0<P.natDegree))).const_mul_atTop (half_pos top))
  have path := single_well_path W (side_germ s (√η)).1 grow yp reg
  have lim := incoming_retained_rate (P:=P) z d (by omega) par top base.parameter side yp before
    (profile_sides base side) (fun x xp h => (base.signs.high s side x xp h).trans (by norm_num)) path
  by_cases high : (sideProfile s (√η)).eval (S.minimum (√η))<Y
  · simpa only [SeedShoulder.incomingAction,ite_eq_left high,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using lim
  · simpa only [SeedShoulder.incomingAction,ite_eq_right high,List.map_nil,List.sum_nil] using lim

/-- For the same actual octic field and its matched reference, the five
positive incoming samples have the signs from Lemma 4.1. One fixed
negative-depth sample is strictly negative for the same field. -/
theorem octic_physical_incoming_samples :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∃ w>0, ∀ᶠ L : ℝ in atTop, ∃ a∈Ioo (-1:ℝ) 0,
      let P := E (√η)+oddPart (√η)
      let gap := fun h => coreIncoming P η L a 1 h-coreIncoming P η L a (-1) h
      displacement (quadraticCore P η L a) (verticalScale η L*34)=0 ∧
      (∀ i : Fin 8, incomingRow i → 0< -((-1:ℝ)^i.val)*gap (localHeight (√η) i)) ∧
      gap 33<0 ∧ gap (-w)<0 := by
  obtain ⟨A,B,seed⟩ := balanced_octic_seed
  filter_upwards [seed] with η S
  let P := E (√η)+oddPart (√η)
  obtain ⟨z,d,degree,top,positive,⟨germ⟩⟩ := physical_inputs S
  change P.natDegree=8 at degree
  have deg : 2<P.natDegree := by omega
  have even : Even P.natDegree := degree ▸ by decide +kernel
  let gp := fun Y p => physicalIncomingGap P η 1 34 Y p
  let gm := fun Y p => physicalIncomingGap P η (-1) 34 Y p
  have sc : Tendsto (fun p : CoreParameter => p.1) coreFilter atTop := tendsto_comap
  have pos (Y : ℝ) : ∀ᶠ p : CoreParameter in coreFilter, 0<strength η p.1 ∧ 0<gp Y p ∧ 0<gm Y p := by
    filter_upwards [sc.eventually (eventually_gt_atTop (0:ℝ))] with p lp
    have h {s : ℝ} (side : s=1 ∨ s= -1) := core_positive_gaps z d deg even top S.parameter lp p.2.2 side
      (Y:=1) (T:=34) zero_lt_one (by norm_num) Y
    exact ⟨sq_pos_of_pos (div_pos S.parameter lp),(h (.inl rfl)).2,(h (.inr rfl)).2⟩
  have rows (i : Fin 8) : ∀ᶠ p in coreFilter, incomingRow i → 0< -((-1:ℝ)^i.val)*(gp (localHeight (√η) i) p-gm (localHeight (√η) i) p) := by
    by_cases yes : incomingRow i
    · let Y := localHeight (√η) i
      have yp := (S.signs.heights i).1
      have yt := (S.signs.heights i).2.trans (by norm_num : (33:ℝ)<34)
      have reg (s : ℝ) (side : s=1 ∨ s= -1) (U : SeedShoulder s)
          (W : SingleWell (sideProfile s (√η)) (U.landing (√η)) (U.peak (√η)) (U.minimum (√η))) :
          Y≠(sideProfile s (√η)).eval (U.minimum (√η)) := by
        have qp := (W.radii.1.trans W.radii.2.1).trans W.radii.2.2
        exact (S.signs.regular i s side _ qp ((W.critical _ qp).mpr (.inr rfl))).symm
      have left := single_rate S (.inl rfl) S.plusWell yp yt (reg 1 (.inl rfl) A S.plusWell)
      have right := single_rate S (.inr rfl) S.minusWell yp yt (reg (-1) (.inr rfl) B S.minusWell)
      exact (compare_gap_rates (pos Y) left right (S.signs.incoming i yes)).mono (fun _ h _ => h)
    · exact .of_forall fun _ h => (yes h).elim
  have high (s : ℝ) (side : s=1 ∨ s= -1) (U : SeedShoulder s)
      (W : SingleWell (sideProfile s (√η)) (U.landing (√η)) (U.peak (√η)) (U.minimum (√η))) :
      33≠(sideProfile s (√η)).eval (U.minimum (√η)) := by
    have qp := (W.radii.1.trans W.radii.2.1).trans W.radii.2.2
    exact (S.signs.high s side _ qp ((W.critical _ qp).mpr (.inr rfl))).ne'
  have LH := single_rate S (.inl rfl) S.plusWell (Y:=33) (by norm_num) (by norm_num) (high 1 (.inl rfl) A S.plusWell)
  have RH := single_rate S (.inr rfl) S.minusWell (Y:=33) (by norm_num) (by norm_num) (high (-1) (.inr rfl) B S.minusWell)
  have negate : 0<(-1:ℝ)*(B.incomingAction (√η) 33-A.incomingAction (√η) 33) := by linarith only [S.signs.incomingHigh]
  have last := compare_gap_rates (pos 33) LH RH negate
  obtain ⟨w,ne,wp⟩ := (S.signs.negative.and (eventually_gt_atTop (0:ℝ))).exists
  have floor (x : ℝ) : 0≤P.eval x := by
    rcases eq_or_ne x 0 with rfl|xn
    · exact z.ge
    · exact (positive x xn).le
  have neg := core_negative_comparison z d deg even top S.parameter wp floor
  have val : radialMass (fun r => P.eval (1*r)) (-w)<radialMass (fun r => P.eval (-1*r)) (-w) := by
    have plus := funext (profile_sides S (.inl rfl))
    have minus := funext (profile_sides S (.inr rfl))
    change radialMass (fun r => (E (√η)+oddPart (√η)).eval (1*r)) (-w)<radialMass (fun r => (E (√η)+oddPart (√η)).eval (-1*r)) (-w)
    rw [← plus,← minus]; simpa only [sideProfile,map_one,one_mul,map_neg,neg_one_mul,← sub_eq_add_neg] using ne
  have whole := (eventually_all.mpr rows).and (last.and (neg.eventually_lt_const (sub_neg.mpr val)))
  rw [coreFilter,eventually_comap] at whole
  refine ⟨w,wp,?_⟩
  filter_upwards [whole,core_matched_reference germ S.parameter (Y:=34) (by norm_num) z d deg even top positive,
    eventually_gt_atTop (0:ℝ)] with L tested ref lp
  obtain ⟨a,⟨ar,close⟩,_⟩ := ref
  let p : CoreParameter := (L,⟨a,Ioo_subset_Icc_self ar⟩)
  obtain ⟨list,lastH,depth⟩ := tested p rfl
  have equal := sub_eq_zero.mp close
  have eq (Y : ℝ) : gp Y p-gm Y p=coreIncoming P η L a 1 Y-coreIncoming P η L a (-1) Y := by
    change (coreIncoming P η L a 1 Y+_)-(coreIncoming P η L a (-1) Y+_)=_
    rw [show lowerHit (field (quadraticCore P η L a) 1) (-1) (verticalScale η L*34)=
      lowerHit (field (quadraticCore P η L a) 1) 1 (verticalScale η L*34) from equal]
    ring
  refine ⟨a,ar,close,?_,?_,?_⟩
  · intro i hi
    have v := list i hi
    rw [eq] at v
    exact v
  · rw [eq] at lastH; linarith only [lastH]
  · have pp : 0<verticalScale η L*strength η L := mul_pos (div_pos (sq_pos_of_pos lp) S.parameter) (sq_pos_of_pos (div_pos S.parameter lp))
    exact ((div_neg_iff.mp depth).resolve_left (fun h => pp.not_gt h.2)).1

end Octic
end ClassicalLienard

