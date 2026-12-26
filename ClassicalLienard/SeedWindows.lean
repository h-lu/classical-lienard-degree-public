module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.WellUpperRate
public import ClassicalLienard.SeedIncoming
public import ClassicalLienard.Assembly
public import ClassicalLienard.Detuning
import all ClassicalLienard.SeedReference
import all ClassicalLienard.SeedIncoming

public section

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard
open scoped Topology
attribute [local irreducible] field lowerHit

private theorem strict_snoc {k : ℕ} {f : Fin k → ℝ} (order : StrictMono f) {H : ℝ} (last : ∀ i, f i<H) :
    StrictMono (Fin.snoc f H) := by
  intro i j ij
  obtain ⟨v,rfl⟩ := i.eq_castSucc_of_ne_last ((ij.trans_le (Fin.le_last _)).ne)
  rcases eq_or_ne j (Fin.last k) with rfl|ne
  · simpa only [Fin.snoc_castSucc,Fin.snoc_last] using last v
  · obtain ⟨u,rfl⟩ := j.eq_castSucc_of_ne_last ne
    simpa only [Fin.snoc_castSucc] using order (show v<u from ij)

namespace Octic
open private physical_inputs from ClassicalLienard.SeedReference
open private profile_sides from ClassicalLienard.SeedIncoming

private theorem full_upper_rate {η s Y : ℝ} {A : SeedShoulder 1} {B : SeedShoulder (-1)} {U : SeedShoulder s}
    (base : BalancedSeed η A B) (side : s=1 ∨ s= -1)
    (W : SingleWell (sideProfile s (√η)) (U.landing (√η)) (U.peak (√η)) (U.minimum (√η)))
    (yp : 0<Y) (before : Y<34)
    (reg : ∀ z>0, (sideProfile s (√η)).derivative.eval z=0 → (sideProfile s (√η)).eval z≠Y) :
    Tendsto (fun p : CoreParameter => -strength η p.1*Real.log (physicalUpperGap (E (√η)+oddPart (√η)) η s 34 Y p)) coreFilter
      (𝓝 (U.upperAction (√η) Y)) := by
  let P := E (√η)+oddPart (√η)
  obtain ⟨z,d,de,top,_,_⟩ := physical_inputs base
  change P.natDegree=8 at de
  have even : Even P.natDegree := de ▸ by decide +kernel
  have pp := W.radii.1.trans W.radii.2.1
  have qp := pp.trans W.radii.2.2
  have peak := (W.critical _ pp).mpr (.inl rfl)
  have minimum := (W.critical _ qp).mpr (.inr rfl)
  exact single_well_upper_gap_rate (P:=P) z d (by omega) even top base.parameter side yp before
    (profile_sides base side) W ((base.signs.high _ side _ pp peak).trans (by norm_num))
    (reg _ qp minimum).symm (reg _ pp peak).symm

/-- All three lists from the octic seed occur simultaneously in a
single physical field at its common matched reference. -/
theorem octic_physical_samples :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∃ w>0, ∀ᶠ L : ℝ in atTop, ∃ a∈Ioo (-1:ℝ) 0,
      let P := E (√η)+oddPart (√η)
      let F := quadraticCore P η L a
      let S := verticalScale η L
      let gap := fun h => coreIncoming P η L a 1 h-coreIncoming P η L a (-1) h
      displacement F (S*34)=0 ∧
        (∀ i : Fin 9, 0<(-1:ℝ)^i.val*displacement F (S*Fin.snoc (α:=fun _ => ℝ) (localHeight (√η)) 33 i)) ∧
        (∀ i : Fin 8, incomingRow i → 0< -((-1:ℝ)^i.val)*gap (localHeight (√η) i)) ∧
        gap 33<0 ∧ gap (-w)<0 := by
  obtain ⟨A,B,base⟩ := balanced_octic_seed
  filter_upwards [base,octic_physical_incoming_samples] with η S incoming
  obtain ⟨w,wp,fixed⟩ := incoming
  let P := E (√η)+oddPart (√η)
  let H : Fin 9 → ℝ := Fin.snoc (α:=fun _ => ℝ) (localHeight (√η)) 33
  obtain ⟨z,d,de,top,_,_⟩ := physical_inputs S
  change P.natDegree=8 at de
  have even : Even P.natDegree := de ▸ by decide +kernel
  have hEnd : H (Fin.last 8)=33 := Fin.snoc_last ..
  have high (i : Fin 9) : 0<H i ∧ H i<34 := by
    refine Fin.lastCases (by rw [hEnd]; norm_num) (fun j => ?_) i
    simpa [H] using And.intro (S.signs.heights j).1 ((S.signs.heights j).2.trans (by norm_num : (33:ℝ)<34))
  have reg (i : Fin 9) (s : ℝ) (side : s=1 ∨ s= -1) (v : ℝ) (vp : 0<v)
      (crit : (sideProfile s (√η)).derivative.eval v=0) : (sideProfile s (√η)).eval v≠H i := by
    exact Fin.lastCases (by rw [hEnd]; exact (S.signs.high s side v vp crit).ne)
      (fun j => by simpa [H] using S.signs.regular j s side v vp crit) i
  have signs (i : Fin 9) : 0<(-1:ℝ)^i.val*(A.upperAction (√η) (H i)-B.upperAction (√η) (H i)) := by
    refine Fin.lastCases ?_ (fun j => by simpa [H] using S.signs.upper j) i
    rw [hEnd,Fin.val_last]; norm_num; exact S.signs.upperHigh
  let g := fun s i => physicalUpperGap P η s 34 (H i)
  have sc : Tendsto (fun p : CoreParameter => p.1) coreFilter atTop := tendsto_comap
  have rows (i : Fin 9) : ∀ᶠ p in coreFilter, 0<(-1:ℝ)^i.val*(g (-1) i p-g 1 i p) := by
    have R := full_upper_rate S (.inl rfl) S.plusWell (high i).1 (high i).2 (reg i 1 (.inl rfl))
    have L := full_upper_rate S (.inr rfl) S.minusWell (high i).1 (high i).2 (reg i (-1) (.inr rfl))
    apply compare_gap_rates _ L R (signs i)
    filter_upwards [sc.eventually (eventually_gt_atTop (0:ℝ))] with p lp
    have pos {s : ℝ} (sides : s=1 ∨ s= -1) := (core_positive_gaps (P:=P) z d (by omega) even top S.parameter lp
      p.2.2 sides (high i).1 (high i).2 (H i)).1
    exact ⟨sq_pos_of_pos (div_pos S.parameter lp),pos (.inr rfl),pos (.inl rfl)⟩
  have all := eventually_all.mpr rows
  rw [coreFilter,eventually_comap] at all
  refine ⟨w,wp,?_⟩
  filter_upwards [fixed,all] with L valid tests
  obtain ⟨a,ar,closed,rest⟩ := valid
  let p : CoreParameter := (L,⟨a,Ioo_subset_Icc_self ar⟩)
  refine ⟨a,ar,closed,?_,rest⟩
  intro i
  have sg := tests p rfl i
  have eq := sub_eq_zero.mp closed
  change lowerHit _ (-1) _=lowerHit _ 1 _ at eq
  have id : g (-1) i p-g 1 i p=displacement (quadraticCore P η L a) (verticalScale η L*H i) := by
    dsimp only [g,physicalUpperGap,displacement,p]
    rw [eq]
    ring
  rwa [id] at sg

/-- Nine disjoint finite brackets of the true exact-degree-eight
system, using all eight local samples, the high sample and a
single common detuning of the matched reference. -/
theorem nine_physical_brackets : ∃ P : ℝ[X], P.eval 0=0 ∧ P.natDegree=8 ∧ Nonempty (Windows P 9) := by
  obtain ⟨A,B,base⟩ := balanced_octic_seed
  obtain ⟨η,S,_,_,large⟩ := (base.and octic_physical_samples).exists
  obtain ⟨L,worked,lp⟩ := (large.and (eventually_gt_atTop (0:ℝ))).exists
  obtain ⟨a,ar,cl,marks,_⟩ := worked
  let P := E (√η)+oddPart (√η)
  let F := quadraticCore P η L a
  let Z := verticalScale η L
  have zp : 0<Z := div_pos (sq_pos_of_pos lp) S.parameter
  obtain ⟨zero,slope,deg,top,_,_⟩ := physical_inputs S
  change P.natDegree=8 at deg
  have even : Even P.natDegree := deg ▸ by decide +kernel
  let h := fun i : Fin 9 => Z*Fin.snoc (α:=fun _ => ℝ) (localHeight (√η)) 33 i
  let H := Z*34
  have z0 : F.eval 0=0 := by simp [F,P,core_eval,zero]
  have fdeg : F.natDegree=8 := (core_degree (P:=P) S.parameter lp a (by omega)).trans deg
  have hEnd : h (Fin.last 8)=Z*33 := by dsimp only [h]; rw [Fin.snoc_last]
  have range (i : Fin 9) : 0<h i ∧ h i<H := by
    have cmp (y : ℝ) (yp : 0<y) (yb : y<34) : 0<Z*y ∧ Z*y<Z*34 :=
      ⟨mul_pos zp yp,mul_lt_mul_of_pos_left yb zp⟩
    refine Fin.lastCases (by rw [hEnd]; exact cmp 33 (by norm_num) (by norm_num)) (fun j => ?_) i
    simpa [h,H] using cmp _ (S.signs.heights j).1 ((S.signs.heights j).2.trans (by norm_num : (33:ℝ)<34))
  have order : StrictMono h := fun _ _ lt => mul_lt_mul_of_pos_left
    (strict_snoc S.signs.increasing (fun i => (S.signs.heights i).2) lt) zp
  have flies (c x : ℝ) (ca : c∈Icc (-1:ℝ) 0) (xp : 0<x) : Bilateral (quadraticCore P η L c) x :=
    core_bilateral (P:=P) zero slope (by omega) even top S.parameter lp ca xp
  have ref : Bilateral F H := flies a H (Ioo_subset_Icc_self ar) (mul_pos zp (by norm_num))
  have old (i : Fin 9) : Bilateral F (h i) := flies a (h i) (Ioo_subset_Icc_self ar) (range i).1
  have strict (i : Fin 9) : displacement F (h i)≠0 := (mul_ne_zero_iff.mp (marks i).ne').2
  have near := detune_references z0 (r:=1) (fun _ => H) h (fun _ => ref) (fun _ => cl) old strict
  obtain ⟨δ,⟨newref,protectedMarks⟩,small,positive⟩ := ((near.filter_mono (nhdsWithin_le_nhds (s:=Ioi 0))).and
    (((eventually_lt_nhds (neg_pos.mpr ar.2)).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
  have dp : 0<δ := positive
  have moved : tilt F δ=quadraticCore P η L (a+δ) := by simp [F,quadraticCore,tilt,add_mul]; ring
  have rotation : a+δ∈Icc (-1:ℝ) 0 := ⟨by linarith only [ar.1,dp],by linarith only [small]⟩
  have last : displacement (tilt F δ) H<0 := by
    have eq := (newref 0).2
    rw [sign_neg (neg_neg_of_pos dp)] at eq
    exact sign_eq_neg_one_iff.mp eq
  have keep (i : Fin 9) : 0<(-1:ℝ)^i.val*displacement (tilt F δ) (h i) := by
    rcases mul_pos_iff.mp (marks i) with ⟨up,up'⟩|⟨dn,dn'⟩
    · exact mul_pos up (pos_of_mul_pos_right (protectedMarks i).2 up'.le)
    · exact mul_pos_of_neg_of_neg dn (neg_of_mul_pos_right (protectedMarks i).2 dn'.le)
  let all : Fin 10 → ℝ := Fin.snoc h H
  have inc : StrictMono all := strict_snoc order (fun i => (range i).2)
  have allEnd : all (Fin.last 9)=H := Fin.snoc_last ..
  have pos (i : Fin 10) : 0<all i := Fin.lastCases (by rw [allEnd]; exact mul_pos zp (by norm_num))
    (fun j => by simpa [all] using (range j).1) i
  have alt (i : Fin 10) : 0<(-1:ℝ)^i.val*displacement (tilt F δ) (all i) := by
    refine Fin.lastCases ?_ (fun j => by simpa [all] using keep j) i
    rw [allEnd,Fin.val_last]; norm_num; exact last
  have W := Windows.of_samples (P:=tilt F δ) all inc (fun i x hx => moved ▸ flies _ x rotation ((pos _).trans_le hx.1)) (by
    intro i
    have x := alt i.castSucc
    have y := alt i.succ
    rw [Fin.val_castSucc] at x
    rw [Fin.val_succ,pow_succ] at y
    have pos := mul_pos x y
    have square : ((-1:ℝ)^i.val)^2=1 := by rw [← pow_mul,mul_comm i.val, pow_mul]; norm_num
    nlinarith only [pos,congrArg (fun z => z*(displacement (tilt F δ) (all i.castSucc)*displacement (tilt F δ) (all i.succ))) square])
  exact ⟨tilt F δ,by simpa using z0,(tilt_degree (by omega : 1<F.natDegree) δ).trans fdeg,⟨W⟩⟩

end Octic

theorem nine_cycles_from_octic {n : ℕ} (hn : 8≤n) : OpenCycles n 9 := by
  obtain ⟨P,z,d,⟨W⟩⟩ := Octic.nine_physical_brackets
  exact W.openCycles_of_degree_le z (by omega) (by omega)

end ClassicalLienard

