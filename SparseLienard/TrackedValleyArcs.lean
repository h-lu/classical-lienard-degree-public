module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.MovingLevel
public import SparseLienard.OneValleyVariation

@[expose] public section

/-! The two positive-height arc sums, with their level inverses and
critical endpoints continued in the actual perturbed polynomial. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial MeasureTheory
open scoped Topology

def valleyArcPair (E Q R : ℝ[X]) (p c h : ℝ) (C A V : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  let initial := radialArc E Q R z 0 (V z)
  let before := radialArc E Q R z 0 (A z)
  let after := radialArc E Q R z (C z) (V z)
  if h<E.eval c then (initial,initial) else if h<E.eval p then (before,before+after)
  else (before+after,before+after)

theorem OneValley.positive_test_radius {E : ℝ[X]} {p c h : ℝ} (S : OneValley E.eval p c) (hp : 0<h)
    (zero : E.eval 0=0) (avoidC : h≠E.eval c) (tail : Tendsto E.eval atTop atTop) :
    ∃ v>0, E.eval v=h ∧ (h<E.eval c → v∈Icc 0 p) ∧ (¬h<E.eval c → c<v) := by
  have cp := S.crest_pos.trans S.crest_lt_floor
  have fall := S.descent (left_mem_Icc.mpr S.crest_lt_floor.le) (right_mem_Icc.mpr S.crest_lt_floor.le) S.crest_lt_floor
  by_cases low : h<E.eval c
  · obtain ⟨v,hv,eq⟩ := intermediate_value_Ioo S.crest_pos.le E.continuous.continuousOn
      (show h∈Ioo (E.eval 0) (E.eval p) from ⟨by rwa [zero],low.trans fall⟩)
    exact ⟨v,hv.1,eq,fun _ => ⟨hv.1.le,hv.2.le⟩,fun n => (n low).elim⟩
  · have high := lt_of_le_of_ne (le_of_not_gt low) avoidC.symm
    obtain ⟨u,cu,above⟩ := ((eventually_gt_atTop c).and (tail.eventually (eventually_gt_atTop h))).exists
    obtain ⟨v,hv,eq⟩ := intermediate_value_Ioo cu.le E.continuous.continuousOn
      (show h∈Ioo (E.eval c) (E.eval u) from ⟨high,above⟩)
    exact ⟨v,cp.trans hv.1,eq,fun h' => (low h').elim,fun _ => hv.1⟩

/-- Actual arc integrals in both perturbed sectors have the printed
first derivatives. The theorem constructs the simple critical point,
its regular landing, and the tested regular height inverse. -/
theorem one_valley_moving_actions {E Q R g : ℝ[X]} {p c a h : ℝ} (S : OneValley E.eval p c)
    (tail : Tendsto E.eval atTop atTop) (zero : E.eval 0=0) (g0 : g.eval 0=0)
    (slope : ∀ x, E.derivative.eval x=x*g.eval x) (q2 : X^2∣Q) (r2 : X^2∣R)
    (critical : ∀ x>0, E.derivative.eval x=0 ↔ x=p ∨ x=c) (simple : E.derivative.derivative.eval c≠0)
    (aa : a∈Ioo 0 p) (level : E.eval a=E.eval c) (hp : 0<h) (hc : h≠E.eval c) (hm : h≠E.eval p) :
    ∃ v>0, E.eval v=h ∧ (h<E.eval c → v∈Icc 0 p) ∧ (¬h<E.eval c → c<v) ∧
      ∃ C : MovingLevel E.derivative Q.derivative R.derivative (fun _ => 0) c,
      ∃ A : MovingLevel E Q R (fun z => perturbedProfile E Q R z (C.point z)) a,
      ∃ V : MovingLevel E Q R (fun _ => h) v, ∀ (s : ℝ → ℝ), HasDerivAt s 0 0 → s 0=0 →
        let I := fun t => valleyArcPair E Q R p c h C.point A.point V.point (t,s t)
        let U := oneValleyVariations E g Q p c h
        HasDerivAt (fun t => (I t).1) U.1 0 ∧ HasDerivAt (fun t => (I t).2) U.2 0 := by
  have cp := S.crest_pos.trans S.crest_lt_floor
  have cc := (critical c cp).mpr (.inr rfl)
  have dn : E.derivative.eval a≠0 := fun eq => ((critical a aa.1).mp eq).elim aa.2.ne (aa.2.trans S.crest_lt_floor).ne
  obtain ⟨C,⟨A⟩⟩ := moving_floor_and_landing E Q R cc simple level dn
  obtain ⟨v,vp,vh,small,big⟩ := S.positive_test_radius hp zero hc tail
  have vr : E.derivative.eval v≠0 := by
    intro no
    rcases (critical v vp).mp no with rfl|rfl
    · exact hm vh.symm
    · exact hc vh.symm
  obtain ⟨V⟩ := moving_level_exists E Q R (h := fun _ => h) contDiffAt_const vh vr
  obtain ⟨k,dk⟩ := exists_radial_slope q2 1
  obtain ⟨w,dw⟩ := exists_radial_slope r2 1
  have dk' (x : ℝ) : Q.derivative.eval x=x*k.eval x := by simpa using (dk x).symm
  have dw' (x : ℝ) : R.derivative.eval x=x*w.eval x := by simpa using (dw x).symm
  refine ⟨v,vp,vh,small,big,C,A,V,?_⟩
  intro s sd sz
  let z := fun t : ℝ => (t,s t)
  have z0 : z 0=0 := Prod.ext rfl sz
  have atC : C.point (z 0)=c := z0 ▸ C.initial
  have atA : A.point (z 0)=a := z0 ▸ A.initial
  have atV : V.point (z 0)=v := z0 ▸ V.initial
  have cm := C.along sd sz
  have am := A.along sd sz
  have vm := V.along sd sz
  have Cder := perturbedProfile_along E Q R cm.1.hasDerivAt sd sz
  have cd : HasDerivAt (fun t => perturbedProfile E Q R (z t) (C.point (z t))) (Q.eval c) 0 := by
    change HasDerivAt _ (E.derivative.eval (C.point (z 0))*_+Q.eval (C.point (z 0))) 0 at Cder
    simpa only [atC,cc,zero_mul,zero_add] using Cder
  have alevel : deriv (fun t => perturbedProfile E Q R (z t) (A.point (z t))) 0=Q.eval c :=
    am.2.deriv_eq.trans cd.deriv
  have vlevel : deriv (fun t => perturbedProfile E Q R (z t) (V.point (z t))) 0=0 :=
    vm.2.deriv_eq.trans (deriv_const _ _)
  change deriv (fun t => perturbedProfile E Q R (t,s t) (A.point (t,s t))) 0=Q.eval c at alevel
  change deriv (fun t => perturbedProfile E Q R (t,s t) (V.point (t,s t))) 0=0 at vlevel
  have gc : g.eval c=0 := (mul_eq_zero.mp ((slope c).symm.trans cc)).resolve_left cp.ne'
  have base := hasDerivAt_const (0:ℝ) (0:ℝ)
  have U0 : radialVariation g Q 0=0 := by simp [radialVariation]
  let U := radialVariation g Q
  let band := U a+g.eval a*Q.eval c
  have initial : HasDerivAt (fun t => radialArc E Q R (z t) 0 (V.point (z t))) (U v) 0 := by
    have d := radialArc_moving_end slope dk' dw' vm.1.hasDerivAt base sd sz g0
    change HasDerivAt _ (U (V.point (z 0))-radialVariation g Q 0+g.eval (V.point (z 0))*_) 0 at d
    simpa only [atV,U0,vlevel,sub_zero,mul_zero,add_zero] using d
  have before : HasDerivAt (fun t => radialArc E Q R (z t) 0 (A.point (z t))) band 0 := by
    have d := radialArc_moving_end slope dk' dw' am.1.hasDerivAt base sd sz g0
    change HasDerivAt _ (U (A.point (z 0))-radialVariation g Q 0+g.eval (A.point (z 0))*_) 0 at d
    simpa only [atA,U0,alevel,sub_zero,band] using d
  have after : HasDerivAt (fun t => radialArc E Q R (z t) (C.point (z t)) (V.point (z t))) (U v-U c) 0 := by
    have d := radialArc_moving_end slope dk' dw' vm.1.hasDerivAt cm.1.hasDerivAt sd sz (by change g.eval (C.point (z 0))=0; rwa [atC])
    change HasDerivAt _ (U (V.point (z 0))-U (C.point (z 0))+g.eval (V.point (z 0))*_) 0 at d
    simpa only [atV,atC,vlevel,mul_zero,add_zero] using d
  have landing := branchInverse_at S.firstRise.injOn (show a∈Icc 0 p from ⟨aa.1.le,aa.2.le⟩)
  rw [level] at landing
  by_cases low : h<E.eval c
  · have iv := branchInverse_at S.firstRise.injOn (small low); rw [vh] at iv
    simpa only [valleyArcPair,oneValleyVariations,low,ite_true,iv] using And.intro initial initial
  · have iv := branchInverse_at S.lastRise.injOn (show v∈Ici c from (big low).le); rw [vh] at iv
    have both := before.add after
    by_cases mid : h<E.eval p
    · simpa only [valleyArcPair,oneValleyVariations,low,mid,ite_false,ite_true,landing,iv,band,U,
        add_sub_assoc,Pi.add_def] using And.intro before both
    · simpa only [valleyArcPair,oneValleyVariations,low,mid,ite_false,landing,iv,band,U,Pi.add_def,
        sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using And.intro both both

end SparseLienard
