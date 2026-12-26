module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.Turning

@[expose] public section

/-! Filippov's potential coordinate on an actual finite Liénard half-flight.
Here s is the loss of ordinate from the common upper launch. -/

noncomputable section
namespace SparseLienard
open Set Filter Hilbert16Target Polynomial
open scoped Topology

private theorem interval_clock_inverse {f : ℝ → ℝ} {T L : ℝ} (hT : 0 < T) (hL : 0 < L)
    (f0 : f 0 = 0) (fT : f T = L) (fc : ContinuousOn f (Icc 0 T)) (inc : StrictMonoOn f (Icc 0 T)) :
    ∃ g : ℝ → ℝ, Continuous g ∧ g 0 = 0 ∧ g L = T ∧
      (∀ s ∈ Icc 0 L, g s ∈ Icc 0 T ∧ f (g s) = s) ∧
      (∀ t ∈ Icc 0 T, g (f t) = t) := by
  let I := Icc 0 T
  let J := Icc 0 L
  have into (t : ℝ) (ht : t ∈ I) : f t ∈ J := by
    constructor
    · rw [← f0]; exact inc.monotoneOn (left_mem_Icc.mpr hT.le) ht ht.1
    · rw [← fT]; exact inc.monotoneOn ht (right_mem_Icc.mpr hT.le) ht.2
  let F : I → J := fun t => ⟨f t,into _ t.property⟩
  have bij : Function.Bijective F := by
    constructor
    · intro u v e; exact Subtype.ext (inc.injOn u.property v.property (congrArg Subtype.val e))
    · intro s
      have val : (s:ℝ) ∈ Icc (f 0) (f T) := by rw [f0,fT]; exact s.property
      obtain ⟨t,ht,eq⟩ := intermediate_value_Icc hT.le fc val
      exact ⟨⟨t,ht⟩,Subtype.ext eq⟩
  have smooth : Continuous F := (continuousOn_iff_continuous_domRestrict.mp fc).subtype_mk _
  let E := (Equiv.ofBijective F bij).toHomeomorphOfContinuousClosed smooth smooth.isClosedMap
  let g := fun s => ((E.symm (projIcc (0:ℝ) L hL.le s) : I) : ℝ)
  have gc : Continuous g := continuous_subtype_val.comp (E.symm.continuous.comp (continuous_projIcc ..))
  have right (s : ℝ) (hs : s ∈ J) : g s ∈ I ∧ f (g s) = s := by
    refine ⟨(E.symm _).property,?_⟩
    have e := congrArg Subtype.val (E.apply_symm_apply (projIcc 0 L hL.le s))
    change f (g s) = (projIcc 0 L hL.le s : ℝ) at e
    simpa only [projIcc_of_mem hL.le hs] using e
  have left (t : ℝ) (ht : t ∈ I) := inc.injOn (right _ (into _ ht)).1 ht (right _ (into _ ht)).2
  exact ⟨g,gc,by simpa only [f0] using left 0 (left_mem_Icc.mpr hT.le),
    by simpa only [fT] using left T (right_mem_Icc.mpr hT.le),right,left⟩

/-- A strictly increasing continuous coordinate on a compact interval has
a continuous inverse, extended constantly beyond the two ends. -/
theorem compact_coordinate_inverse {F : ℝ → ℝ} {a b : ℝ} (ab : a < b)
    (fc : ContinuousOn F (Icc a b)) (inc : StrictMonoOn F (Icc a b)) :
    ∃ v : ℝ → ℝ, Continuous v ∧ (∀ z ∈ Icc (F a) (F b), v z ∈ Icc a b ∧ F (v z)=z) ∧
      ∀ x ∈ Icc a b, v (F x)=x := by
  let f := fun t => F (a+t)-F a
  let I := Icc 0 (b-a)
  have mem (s : ℝ) (hs : s ∈ I) : a+s ∈ Icc a b := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have c : ContinuousOn f I := (fc.comp (continuousOn_const.add continuousOn_id) mem).sub continuousOn_const
  have strict : StrictMonoOn f I := fun s hs t ht st => sub_lt_sub_right
    (inc (mem s hs) (mem t ht) (by linarith)) _
  have fb : F a < F b := inc (left_mem_Icc.mpr ab.le) (right_mem_Icc.mpr ab.le) ab
  obtain ⟨g,gc,_,_,r,l⟩ := interval_clock_inverse (sub_pos.mpr ab) (sub_pos.mpr fb)
    (f := f) (by simp [f]) (by simp [f]) c strict
  refine ⟨fun z => a+g (z-F a),continuous_const.add (gc.comp (continuous_id.sub continuous_const)),?_,?_⟩
  · intro z hz
    obtain ⟨hs,eq⟩ := r (z-F a) ⟨sub_nonneg.mpr hz.1,sub_le_sub_right hz.2 _⟩
    exact ⟨mem _ hs,sub_left_inj.mp eq⟩
  · intro x hx
    have left := l (x-a) ⟨sub_nonneg.mpr hx.1,sub_le_sub_right hx.2 _⟩
    simp only [f,add_sub_cancel] at left
    change a+g (F x-F a)=x
    rw [left,add_sub_cancel]

/-- Radial graph of an ordinary half-flight as a function of the lost
ordinate s = h−y. The potential is the square of the radius divided by two. -/
structure PotentialGraph (q : ℝ → ℝ) (ε h b : ℝ) where
  radius : ℝ → ℝ
  continuous : ContinuousOn radius (Icc 0 (h-b))
  start : radius 0 = 0
  finish : radius (h-b) = 0
  positive : ∀ s ∈ Ioo 0 (h-b), 0 < radius s
  equation : ∀ s ∈ Ioo 0 (h-b), HasDerivAt (fun v => (radius v)^2/2)
    ((h-s-q (radius s))/ε) s

theorem PotentialGraph.radius_nonneg {q : ℝ → ℝ} {ε h b : ℝ} (G : PotentialGraph q ε h b)
    {s : ℝ} (hs : s ∈ Icc 0 (h-b)) : 0 ≤ G.radius s := by
  rcases hs.1.eq_or_lt with e|l
  · rw [← e,G.start]
  rcases hs.2.eq_or_lt with e|r
  · rw [e,G.finish]
  exact (G.positive _ ⟨l,r⟩).le

/-- The ordinate strictly decreases on the closed duration of either oriented half. -/
theorem HalfFlight.ordinate_strictAnti {P : ℝ[X]} {ε σ h b : ℝ} (H : HalfFlight (field P ε) σ h b)
    (he : 0 < ε) : StrictAntiOn (fun t => H.path t 1) (Icc 0 H.time) := by
  apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
    ((continuous_apply 1).comp_continuousOn H.solves.continuousOn) (f' := fun t => -ε*(σ*H.path t 0))
  · intro t ht
    rw [interior_Icc] at ht
    have d := (H.solves t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    convert! (hasDerivAt_pi.mp d 1).hasDerivWithinAt using 1
    simp; ring
  · intro t ht
    rw [interior_Icc] at ht
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos he) (H.side t ht)

/-- Construct the radial graph by inverting the strictly decreasing
physical ordinate. This also identifies every radius with its trajectory point. -/
theorem HalfFlight.potential {P : ℝ[X]} {ε σ h b : ℝ} (H : HalfFlight (field P ε) σ h b)
    (he : 0 < ε) (unit : σ*σ = 1) :
    ∃ G : PotentialGraph (fun r => P.eval (σ*r)) ε h b,
      ∀ t ∈ Icc 0 H.time, G.radius (h-H.path t 1) = σ*H.path t 0 := by
  let I := Icc 0 H.time
  let L := h-b
  let J := Icc 0 L
  let loss := fun t => h-H.path t 1
  let r := fun t => σ*H.path t 0
  have Lpos : 0 < L := sub_pos.mpr (H.lower_neg.trans H.upper_pos)
  have rc : ContinuousOn r I := continuousOn_const.mul
    ((continuous_apply 0).comp_continuousOn H.solves.continuousOn)
  have c : ContinuousOn loss I := continuousOn_const.sub
    ((continuous_apply 1).comp_continuousOn H.solves.continuousOn)
  have d (t : ℝ) (ht : t ∈ Ioo 0 H.time) : HasDerivAt loss (ε*r t) t := by
    have raw := (H.solves t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    convert! (hasDerivAt_pi.mp raw 1).const_sub h using 1
    simp [r]; ring
  have strict : StrictMonoOn loss I := by
    intro a ha c hc ac
    exact sub_lt_sub_left (H.ordinate_strictAnti he ha hc ac) h
  have f0 : loss 0 = 0 := by simp [loss,H.start]
  have fend : loss H.time = L := by simp [loss,L,H.finish]
  obtain ⟨g,gc,g0,gL,right,left⟩ := interval_clock_inverse H.time_pos Lpos f0 fend c strict
  have inside s (hs : s ∈ Ioo 0 L) : g s ∈ Ioo 0 H.time := by
    obtain ⟨gt,eq⟩ := right s ⟨hs.1.le,hs.2.le⟩
    exact ⟨gt.1.lt_of_ne (fun e => hs.1.ne (by rwa [← e, f0] at eq)),
      gt.2.lt_of_ne (fun e => hs.2.ne (by rw [e, fend] at eq; exact eq.symm))⟩
  let rad := fun s => r (g s)
  have drad (s : ℝ) (hs : s ∈ Ioo 0 L) :
      HasDerivAt (fun v => (rad v)^2/2) ((h-s-P.eval (σ*rad s))/ε) s := by
    have gt := inside s hs
    have pos : 0 < r (g s) := H.side _ gt
    have inv := HasDerivAt.of_local_left_inverse gc.continuousAt (d _ gt) (mul_pos he pos).ne'
      (Filter.mem_of_superset (Icc_mem_nhds hs.1 hs.2) fun v hv => (right v hv).2)
    have raw := (((H.radial_velocity unit gt).comp s inv).pow 2).div_const 2
    have yr : h-H.path (g s) 1 = s := (right s ⟨hs.1.le,hs.2.le⟩).2
    have xx : σ*rad s = H.path (g s) 0 := by simp [rad,r,← mul_assoc,unit]
    convert! raw using 1
    rw [xx,show h-s = H.path (g s) 1 by linarith]
    change _ = 2*(r (g s))^(2-1)*((H.path (g s) 1 - P.eval (H.path (g s) 0))*(ε*r (g s))⁻¹)/2
    field_simp
    norm_num
  refine ⟨⟨rad,rc.comp gc.continuousOn (fun s hs => (right s hs).1),?_,?_,?_,drad⟩,?_⟩
  · simp [rad,g0,r,H.start]
  · change r (g L) = 0
    simp [gL,r,H.finish]
  · exact fun s hs => H.side _ (inside s hs)
  · intro t ht
    change r (g (loss t)) = r t
    rw [left t ht]

end SparseLienard
