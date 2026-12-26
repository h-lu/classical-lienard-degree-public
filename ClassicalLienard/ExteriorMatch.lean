module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.CapGeometry
public import SparseLienard.ThreeMatches

public section

noncomputable section
namespace ClassicalLienard.Cap
open Set SparseLienard

private theorem rectangle_zero (f g : ℝ × ℝ → ℝ) {l h b t : ℝ} (width : l<h) (height : b<t)
    (fc : ContinuousOn f (Icc l h ×ˢ Icc b t)) (gc : ContinuousOn g (Icc l h ×ˢ Icc b t))
    (fl : ∀ y ∈ Icc b t, f (l,y) < 0) (fh : ∀ y ∈ Icc b t, 0 < f (h,y))
    (gb : ∀ x ∈ Icc l h, g (x,b) < 0) (gt : ∀ x ∈ Icc l h, 0 < g (x,t)) :
    ∃ p ∈ Ioo l h ×ˢ Ioo b t, f p=0 ∧ g p=0 := by
  let π := fun p : Triple => (p.1,p.2.1)
  let D := rectangle (l,b,-1) (h,t,1)
  have map : MapsTo π D (Icc l h ×ˢ Icc b t) := fun _ e => ⟨e.1,e.2.1⟩
  have pc : Continuous π := by dsimp [π]; fun_prop
  let F := fun p : Triple => (f (π p),g (π p),p.2.2)
  have cont : ContinuousOn F D := (fc.comp pc.continuousOn map).prodMk
    ((gc.comp pc.continuousOn map).prodMk (continuous_snd.comp continuous_snd).continuousOn)
  obtain ⟨p,hp,eq⟩ := three_matches F (lo:=(l,b,-1)) (hi:=(h,t,1)) ⟨width,height,by norm_num⟩ cont
    (fun p hp e => by change f (p.1,p.2.1)<0; rw [e]; exact fl _ hp.2.1)
    (fun p hp e => by change 0<f (p.1,p.2.1); rw [e]; exact fh _ hp.2.1)
    (fun p hp e => by change g (p.1,p.2.1)<0; rw [e]; exact gb _ hp.1)
    (fun p hp e => by change 0<g (p.1,p.2.1); rw [e]; exact gt _ hp.1)
    (fun _ _ e => by rw [e]; norm_num) (fun _ _ e => by rw [e]; norm_num)
  have fz : f (π p)=0 := congrArg Prod.fst eq
  have gz : g (π p)=0 := congrArg (fun v : Triple => v.2.1) eq
  have xl : l < p.1 := hp.1.1.lt_of_ne (fun e => (fl p.2.1 hp.2.1).ne (by simpa only [π,← e] using fz))
  have xh : p.1 < h := hp.1.2.lt_of_ne (fun e => (fh p.2.1 hp.2.1).ne' (by simpa only [π,e] using fz))
  have yb : b < p.2.1 := hp.2.1.1.lt_of_ne (fun e => (gb p.1 hp.1).ne (by simpa only [π,← e] using gz))
  have yt : p.2.1 < t := hp.2.1.2.lt_of_ne (fun e => (gt p.1 hp.1).ne' (by simpa only [π,e] using gz))
  exact ⟨π p,⟨⟨xl,xh⟩,⟨yb,yt⟩⟩,fz,gz⟩

/-- Two finite-radius matches in the same coefficient rectangle, deduced from
the four quantitative face estimates. H are the references; h are the
two upper heights at the prescribed translated physical entrances. -/
theorem matches_of_face_errors (Hplus Hminus hplus hminus : ℝ × ℝ → ℝ) (V : ℝ → ℝ)
    {l u d ε scale eH eV : ℝ} (lu : l<u) (dp : 0<d) (ep : 0<ε)
    (height_error : eH < 2*scale*d)
    (left_error : 2*scale*V l + eV < 0) (right_error : 0 < 2*scale*V u - eV)
    (gap : ∀ p ∈ Icc l u ×ˢ Icc (-d) d, 0 < Hplus p - hplus p ∧ 0 < Hminus p - hminus p)
    (hp : ContinuousOn Hplus (Icc l u ×ˢ Icc (-d) d)) (hm : ContinuousOn Hminus (Icc l u ×ˢ Icc (-d) d))
    (cp : ContinuousOn hplus (Icc l u ×ˢ Icc (-d) d)) (cm : ContinuousOn hminus (Icc l u ×ˢ Icc (-d) d))
    (ref : ∀ p ∈ Icc l u ×ˢ Icc (-d) d, |(Hplus p-Hminus p)-2*scale*p.2| ≤ eH)
    (act : ∀ p ∈ Icc l u ×ˢ Icc (-d) d,
      |ε*Real.log ((Hplus p-hplus p)/(Hminus p-hminus p))+2*scale*V p.1| ≤ eV) :
    ∃ p ∈ Ioo l u ×ˢ Ioo (-d) d, Hplus p=Hminus p ∧ hplus p=hminus p := by
  let box := Icc l u ×ˢ Icc (-d) d
  let g := fun p : ℝ×ℝ => Hplus p-Hminus p
  let f := fun p : ℝ×ℝ => -ε*Real.log ((Hplus p-hplus p)/(Hminus p-hminus p))
  have fc : ContinuousOn f box := continuousOn_const.mul
    (Real.continuousOn_log.comp ((hp.sub cp).div (hm.sub cm) (fun p loc => (gap p loc).2.ne'))
      (fun p loc => (div_pos (gap p loc).1 (gap p loc).2).ne'))
  have sign (p : ℝ×ℝ) (inside : p ∈ box) :
      2*scale*V p.1-eV ≤ f p ∧ f p ≤ 2*scale*V p.1+eV := by
    obtain ⟨a,b⟩ := abs_le.mp (act p inside)
    dsimp only [f]
    constructor <;> linarith only [a,b]
  obtain ⟨p,loc,fz,gz⟩ := rectangle_zero f g lu (neg_lt_self dp) fc (hp.sub hm)
    (fun y hy => (sign (l,y) ⟨left_mem_Icc.mpr lu.le,hy⟩).2.trans_lt left_error)
    (fun y hy => right_error.trans_le (sign (u,y) ⟨right_mem_Icc.mpr lu.le,hy⟩).1)
    (fun x hx => by
      have b := (abs_le.mp (ref (x,-d) ⟨hx,left_mem_Icc.mpr (neg_lt_self dp).le⟩)).2
      change Hplus (x,-d)-Hminus (x,-d)<0
      dsimp only at b
      linarith only [b,height_error])
    (fun x hx => by
      have a := (abs_le.mp (ref (x,d) ⟨hx,right_mem_Icc.mpr (neg_lt_self dp).le⟩)).1
      change 0<Hplus (x,d)-Hminus (x,d)
      dsimp only at a
      linarith only [a,height_error])
  have positive := gap p ⟨Ioo_subset_Icc_self loc.1,Ioo_subset_Icc_self loc.2⟩
  have heq := sub_eq_zero.mp gz
  have logzero := (mul_eq_zero.mp fz).resolve_left (neg_ne_zero.mpr ep.ne')
  have eq : (Hplus p-hplus p)/(Hminus p-hminus p) = 1 := Real.log_injOn_pos
    (Set.mem_Ioi.mpr (div_pos positive.1 positive.2)) (Set.mem_Ioi.mpr zero_lt_one) (logzero.trans Real.log_one.symm)
  have equal := (div_eq_one_iff_eq positive.2.ne').mp eq
  exact ⟨p,loc,heq,by linarith only [equal,heq]⟩

end ClassicalLienard.Cap
