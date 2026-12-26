module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.ReferenceStrip
public import SparseLienard.IncomingScaling
import all ClassicalLienard.QuadraticCore

public section

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard Hilbert16Target
open scoped Topology
open private selectedCurve normalized_graph core_normalization from ClassicalLienard.QuadraticCore

/-- Exact incoming gap on a true half-flight. The prescribed-height
incoming graph is strictly below the entire radial profile. Its
vertical distance from the finite trajectory solves a linear equation
even as that trajectory turns. -/
theorem incoming_gap_identity {P : ℝ[X]} {ε σ u h b : ℝ} {f : ℝ → ℝ}
    (zero : P.eval 0=0) (unit : σ*σ=1) (H : HalfFlight (field P ε) σ h b)
    (F : IncomingGraph (fun r => P.eval (σ*r)) ε u f) :
    let r := fun t => σ*H.path t 0
    0<b-f 0 ∧ b-f 0=(h-f 0)*Real.exp (∫ t in (0:ℝ)..H.time, -ε*r t/(P.eval (σ*r t)-f (r t))) := by
  intro r
  let y := fun t => H.path t 1
  let q := fun x => P.eval (σ*x)
  let k := fun t => -ε*r t/(q (r t)-f (r t))
  let D := fun t => y t-f (r t)
  let I := Icc (0:ℝ) H.time
  have radii (t : ℝ) (ht : t∈I) : r t∈Ici 0 := by
    rcases ht.1.eq_or_lt with e|l
    · simp [← e,r,H.start]
    rcases ht.2.eq_or_lt with e|h
    · simp [e,r,H.finish]
    exact (H.side t ⟨l,h⟩).le
  have rc : ContinuousOn r I := continuousOn_const.mul ((continuous_apply 0).comp_continuousOn H.solves.continuousOn)
  have yc : ContinuousOn y I := (continuous_apply 1).comp_continuousOn H.solves.continuousOn
  have fc := F.graph.continuous.comp rc radii
  have qc : Continuous q := P.continuous.comp (continuous_const.mul continuous_id)
  have kc : ContinuousOn k I := (continuousOn_const.mul rc).div ((qc.comp_continuousOn rc).sub fc)
    (fun t ht => (sub_pos.mpr (F.graph.below _ (radii _ ht))).ne')
  have dc : ContinuousOn D I := yc.sub fc
  have eq := SparseLienard.linear_transport H.time_pos.le dc kc (by
    intro t ht
    have reg := H.radial_velocity unit ht
    have rp := H.side t ht
    have fd := F.graph.equation (r t) (by rwa [interior_Ici])
    have den := (sub_pos.mpr (F.graph.below _ rp.le)).ne'
    have ode := hasDerivAt_pi.mp ((H.solves t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)) 1
    have yd : HasDerivAt y (-ε*r t) t := by
      convert! ode using 1
      dsimp only [r]; simp; ring
    convert! yd.sub (fd.comp t reg) using 1
    dsimp only [D,k,q,r,y] at *
    rw [← mul_assoc σ σ,unit,one_mul] at den ⊢
    field_simp; ring)
  have start : f 0<0 := by simpa [zero] using F.graph.below 0 (self_mem_Ici)
  have e : b-f 0=(h-f 0)*Real.exp (∫ t in (0:ℝ)..H.time,k t) := by
    simpa only [D,y,r,H.start,H.finish,axis_x,axis_y,mul_zero] using eq
  exact ⟨e ▸ mul_pos (sub_pos.mpr (start.trans H.upper_pos)) (Real.exp_pos _),e⟩

/-- A linear coefficient is allowed. Distinct upper launches on either
side have strictly oppositely ordered lower hits. -/
theorem strict_hit_of_launch {P : ℝ[X]} {ε σ h k b c : ℝ} (ep : 0<ε) (unit : σ*σ=1)
    (F : HalfFlight (field P ε) σ h b) (H : HalfFlight (field P ε) σ k c) (hk : h<k) : c<b := by
  rcases lt_trichotomy c b with lt|eq|wrong
  · exact lt
  · subst c
    obtain ⟨V,_,_⟩ := F.exists_flip
    obtain ⟨W,_,_⟩ := H.exists_flip
    have same := (V.unique_hit W).2
    linarith only [same,hk]
  · obtain ⟨U,_⟩ := F.potential ep unit
    obtain ⟨V,_⟩ := H.potential ep unit
    let D := fun y => ordinatePotential V y-ordinatePotential U y
    have ch := H.lower_neg.trans F.upper_pos
    have cc : ContinuousOn D (Icc c h) := ((((ordinate_continuous V).mono (Icc_subset_Icc_right hk.le)).pow 2).div_const 2).sub
       ((((ordinate_continuous U).mono (Icc_subset_Icc_left wrong.le)).pow 2).div_const 2)
    have vr := V.positive (k-h) ⟨sub_pos.mpr hk,by linarith only [ch]⟩
    have ur := U.positive (h-c) ⟨sub_pos.mpr ch,by linarith only [wrong]⟩
    have dl : D c<0 := by simp [D,ordinatePotential,ordinateRadius,V.finish]; positivity
    have dh : 0<D h := by simp [D,ordinatePotential,ordinateRadius,U.start]; positivity
    obtain ⟨z,hz,hit⟩ := intermediate_value_Icc ch.le cc (show (0:ℝ)∈Icc (D c) (D h) from ⟨dl.le,dh.le⟩)
    have cz := hz.1.lt_of_ne (by rintro rfl; exact dl.ne hit)
    have strict := (upper_band_secant ep U V hk (wrong.trans cz) cz hz.2).1 z (left_mem_Icc.mpr hz.2)
    exact (strict.ne' hit).elim

private theorem core_incoming_graph {P : ℝ[X]} (zero : P.eval 0=0) (slope : P.derivative.eval 0=0)
    (deg : 2<P.natDegree) (even : Even P.natDegree) (top : 0<P.leadingCoeff)
    {η L a σ : ℝ} (ep : 0<η) (lp : 0<L) (rot : a∈Icc (-1:ℝ) 0) (side : σ=1 ∨ σ= -1) (Y : ℝ) :
    ∃ f, IncomingGraph (fun r => (quadraticCore P η L a).eval (σ*r)) 1 (verticalScale η L*Y) f ∧
      f 0= -coreIncoming P η L a σ Y := by
  let V := verticalScale η L
  let Q := tilt P (a*(η/L))
  let y := selectedCurve Q (strength η L) σ Y
  have g := normalized_graph zero slope deg even top (div_pos ep lp) rot side Y
  have vp : 0<V := div_pos (sq_pos_of_pos lp) ep
  have scale : (η/L)^2*(V/L)^2=1 := by dsimp [V,verticalScale]; field_simp
  have model : (fun r => V*Q.eval (σ*(r/L)))=fun r => (quadraticCore P η L a).eval (σ*r) := by
    funext r
    rw [← core_normalization P ep lp a,eval_rescaled,mul_div_assoc]
  have physical := g.rescale lp vp
  change IncomingGraph (fun r => V*Q.eval (σ*(r/L))) ((η/L)^2*(V/L)^2) (V*Y) (fun r => V*y (r/L)) at physical
  rw [scale,model] at physical
  exact ⟨_,physical,by simp [V,y,Q,coreIncoming]⟩

/-- Both gaps in Proposition 3.1(ii) are genuine strictly positive
differences of physical ordinates for every scale and permitted tilt. -/
theorem core_positive_gaps {P : ℝ[X]} (zero : P.eval 0=0) (slope : P.derivative.eval 0=0)
    (deg : 2<P.natDegree) (even : Even P.natDegree) (top : 0<P.leadingCoeff)
    {η L a σ Y T : ℝ} (ep : 0<η) (lp : 0<L) (rot : a∈Icc (-1:ℝ) 0) (side : σ=1 ∨ σ= -1)
    (yp : 0<Y) (below : Y<T) (entrance : ℝ) :
    let Pₗ := quadraticCore P η L a
    let S := verticalScale η L
    0<lowerHit (field Pₗ 1) σ (S*Y)-lowerHit (field Pₗ 1) σ (S*T) ∧
    0<coreIncoming P η L a σ entrance+lowerHit (field Pₗ 1) σ (S*T) := by
  intro Pₗ S
  have sp : 0<S := div_pos (sq_pos_of_pos lp) ep
  have unit : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
  have mem : σ∈({(1:ℝ),-1}:Set ℝ) := by simpa using side
  obtain ⟨b,⟨F⟩⟩ := core_bilateral zero slope deg even top ep lp rot (mul_pos sp yp) σ mem
  obtain ⟨c,⟨H⟩⟩ := core_bilateral zero slope deg even top ep lp rot (mul_pos sp (yp.trans below)) σ mem
  obtain ⟨f,g,intercept⟩ := core_incoming_graph zero slope deg even top ep lp rot side entrance
  have eq := (incoming_gap_identity (P:=Pₗ) (by simp [Pₗ,core_eval,zero]) unit H g).1
  rw [intercept,sub_neg_eq_add] at eq
  rw [lowerHit_eq F,lowerHit_eq H]
  exact ⟨sub_pos.mpr (strict_hit_of_launch zero_lt_one unit F H (mul_lt_mul_of_pos_left below sp)),by simpa [add_comm] using eq⟩

end ClassicalLienard

