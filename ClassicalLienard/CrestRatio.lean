module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import ClassicalLienard.CrestAxis
import all ClassicalLienard.CrestAxis

public section

noncomputable section
namespace ClassicalLienard
open Set Filter Polynomial SparseLienard MeasureTheory
open scoped Topology
open private upper_antitone from ClassicalLienard.CrestAxis

/-- A regular descent after a positive cut controls the ordinary axis
gap ratio, including the singular linear term on the inner strip. -/
theorem annular_log_gap {φ ν : ℝ → ℝ} {ε c p a b B T T₀ k h h₀ M N M₁ length low high δ : ℝ}
    (A : UpperTurnGraph φ ε B k) (D : UpperTurnGraph φ ε T h) (D₀ : UpperTurnGraph φ ε T₀ h₀)
    (fc : ContinuousOn φ (Icc 0 B)) (ep : 0<ε) (cp : 0≤c) (ord : c≤p) (past : p<a)
    (localReg : DescentControl (fun x => φ (c+x)) (fun x => ν (c+x)) (a-c) (B-c) M N M₁)
    (room : ε≤B-b) (mp : 0≤M) (np : 0<N) (m₁p : 0≤M₁) (width : b-a≤length)
    (ht : T∈Icc a b) (ht₀ : T₀∈Icc a b) (lp : 0<low) (atPeak : low≤φ p) (cap : k≤high)
    (dp : 0<δ) (crest : ∀ x∈Icc 0 c, φ x+δ≤φ p) :
    |Real.log ((k-h)/(k-h₀)) + (∫ x in T₀..T, ν x^2)/ε| ≤
      ratioError M N M₁ length low high + Real.log (high/low) + ε/δ^2*c := by
  have bB : b<B := by linarith only [ep,room]
  have ta := past.trans_le ht.1
  have ta₀ := past.trans_le ht₀.1
  have tb := ht.2.trans_lt bB
  have tb₀ := ht₀.2.trans_lt bB
  have ca := ord.trans_lt past
  have cT := ord.trans_lt ta
  have cT₀ := ord.trans_lt ta₀
  have cB := cT.trans tb
  have left := axis_log_transport A D ep tb fc cp ord ta dp crest
  have right := axis_log_transport A D₀ ep tb₀ fc cp ord ta₀ dp crest
  let Ac := cutUpper A cp cB
  let Dc := cutUpper D cp cT
  let D₀c := cutUpper D₀ cp cT₀
  have order {v t : ℝ} (F : UpperTurnGraph φ ε t v) (below : t<B) (ct : c<t) :
      v<k ∧ F.ordinate c<A.ordinate c := by
    have launch := A.later_above F below fc 0 (left_mem_Icc.mpr F.positive.le)
    rw [A.launch,F.launch] at launch
    exact ⟨launch,A.later_above F below fc c ⟨cp,ct.le⟩⟩
  obtain ⟨hk,hck⟩ := order D tb cT
  obtain ⟨h₀k,h₀ck⟩ := order D₀ tb₀ cT₀
  have bounded {v t : ℝ} (F : UpperTurnGraph φ ε t v) (pt : p<t) (vh : v≤high) : F.ordinate c∈Icc low high := by
    have pp := cp.trans ord
    have ct := ord.trans_lt pt
    have f := upper_antitone F ep
    have up := f ⟨show (0:ℝ)≤0 by rfl,F.positive.le⟩ ⟨cp,ct.le⟩ cp
    rw [F.launch] at up
    exact ⟨(atPeak.trans (F.above p ⟨pp,pt⟩).le).trans (f ⟨cp,ct.le⟩ ⟨pp,pt.le⟩ ord),up.trans vh⟩
  have abnd := bounded A (ta.trans tb) cap
  have dbnd := bounded D ta (hk.le.trans cap)
  have d₀bnd := bounded D₀ ta₀ (h₀k.le.trans cap)
  have estimate := Ac.log_deficit_ratio Dc D₀c localReg ep (sub_nonneg.mpr ca.le)
    (b:=b-c) (by linarith only [room]) mp np m₁p (by linarith only [width] : b-c-(a-c)≤length)
    ⟨sub_le_sub_right ht.1 c,sub_le_sub_right ht.2 c⟩ ⟨sub_le_sub_right ht₀.1 c,sub_le_sub_right ht₀.2 c⟩ lp abnd dbnd d₀bnd
  have shift := intervalIntegral.integral_comp_add_left (a:=T₀-c) (b:=T-c) (fun x => ν x^2) c
  simp only [add_sub_cancel] at shift
  rw [shift] at estimate
  have correct := log_gap_correction lp dbnd.1 d₀bnd.1 hck h₀ck abnd.2
  rw [Real.log_div (sub_pos.mpr hk).ne' (sub_pos.mpr h₀k).ne']
  rw [Real.log_div (sub_pos.mpr hck).ne' (sub_pos.mpr h₀ck).ne'] at correct
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp estimate).1,(abs_le.mp estimate).2,(abs_le.mp correct).1,
    (abs_le.mp correct).2,left.1,left.2,right.1,right.2]

/-- The estimate concerns actual polynomial half-flights on one side. -/
theorem halfFlight_annular_log_gap {P : ℝ[X]} {ε σ k h h₀ q v v₀ : ℝ}
    (A : HalfFlight (field P ε) σ k q) (D : HalfFlight (field P ε) σ h v)
    (D₀ : HalfFlight (field P ε) σ h₀ v₀) (ep : 0<ε) (unit : σ*σ=1) (zero : P.eval 0=0)
    {φ ν : ℝ → ℝ} (profile : ∀ r : ℝ, 0≤r → φ (r^2/2)=P.eval (σ*r))
    {c p a b M N M₁ length low high δ : ℝ} (fc : ContinuousOn φ (Icc 0 (turnPotential P ε σ k)))
    (cp : 0≤c) (ord : c≤p) (past : p<a)
    (reg : DescentControl (fun x => φ (c+x)) (fun x => ν (c+x)) (a-c) (turnPotential P ε σ k-c) M N M₁)
    (room : ε≤turnPotential P ε σ k-b) (mp : 0≤M) (np : 0<N) (m₁p : 0≤M₁) (width : b-a≤length)
    (ht : turnPotential P ε σ h∈Icc a b) (ht₀ : turnPotential P ε σ h₀∈Icc a b)
    (lp : 0<low) (atPeak : low≤φ p) (cap : k≤high) (dp : 0<δ) (crest : ∀ x∈Icc 0 c, φ x+δ≤φ p) :
    |Real.log ((k-h)/(k-h₀)) + (∫ x in turnPotential P ε σ h₀..turnPotential P ε σ h, ν x^2)/ε| ≤
      ratioError M N M₁ length low high + Real.log (high/low) + ε/δ^2*c := by
  obtain ⟨G,_⟩ := A.upper_turn_graph ep unit zero profile
  obtain ⟨F,_⟩ := D.upper_turn_graph ep unit zero profile
  obtain ⟨F₀,_⟩ := D₀.upper_turn_graph ep unit zero profile
  exact annular_log_gap G F F₀ fc ep cp ord past reg room mp np m₁p width ht ht₀ lp atPeak cap dp crest

end ClassicalLienard
