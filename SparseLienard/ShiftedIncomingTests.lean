module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.IncomingMarkUniqueness
public import SparseLienard.BalancedDepthTests

@[expose] public section

/-! A single translation of the left prescribed heights preserves strict finite
incoming tests. At a sufficiently deep height the translated physical gap is
less than minus half the translation, as used before the terminal fold. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology

def ShiftedIncomingHits (P : ℝ[X]) (h s sign : ℝ) : Prop :=
  ∃ r l : ℝ, PhysicalIncomingMark P 1 h r ∧ PhysicalIncomingMark P (-1) (h+s) l ∧ 0<sign*(r-l)

def DeepIncomingTest (P : ℝ[X]) (h s : ℝ) : Prop :=
  ∃ r l : ℝ, PhysicalIncomingMark P 1 h r ∧ PhysicalIncomingMark P (-1) (h+s) l ∧
    |r-h|<s/4 ∧ |l-(h+s)|<s/4 ∧ r-l< -s/2

theorem finite_incoming_shifts {ι : Type*} [Finite ι] {P : ℝ[X]} (dvd : X^2∣P)
    {d : ℝ} (dp : 2<d) (tails : ∀ σ : ℝ, σ=1 ∨ σ= -1 → ∃ c>0, ∃ K : ℝ, ∀ x≥K, c*x^d≤P.eval (σ*x))
    (H sign : ι → ℝ) (tests : ∀ i, SignedIncomingHits P (H i) (sign i)) :
    (∀ᶠ s : ℝ in 𝓝 0, ∀ i, ShiftedIncomingHits P (H i) s (sign i)) ∧
    ∀ s : ℝ, 0<s → ∀ᶠ h : ℝ in atBot, DeepIncomingTest P h s := by
  obtain ⟨cp,cpp,Kp,tailp⟩ := tails 1 (.inl rfl)
  obtain ⟨cm,cmp,Km,tailm⟩ := tails (-1) (.inr rfl)
  have up : (1:ℝ)*1=1 := by norm_num
  have um : (-1:ℝ)*(-1)=1 := by norm_num
  let R := polynomialIncomingFamily dvd zero_lt_one up cpp dp tailp
  let L := polynomialIncomingFamily dvd zero_lt_one um cmp dp tailm
  have right (h) : PhysicalIncomingMark P 1 h (R.intercept h) :=
    (R.solves h).unit_physical_mark up cpp (by linarith : 1<d) tailp
  have left (h) : PhysicalIncomingMark P (-1) h (L.intercept h) :=
    (L.solves h).unit_physical_mark um cmp (by linarith : 1<d) tailm
  have rc : ContinuousOn (fun x : ℝ => P.eval (1*x)) (Ici 0) := by fun_prop
  have lc : ContinuousOn (fun x : ℝ => P.eval ((-1)*x)) (Ici 0) := by fun_prop
  constructor
  · apply eventually_all.mpr
    intro i
    obtain ⟨r,l,rmark,lmark,strict⟩ := tests i
    have pos : 0<sign i*(R.intercept (H i)-L.intercept (H i)) := by
      unfold IncomingFamily.intercept
      rw [← rmark.on_graph up (R.solves _),← lmark.on_graph um (L.solves _)]; exact strict
    have shift : Tendsto (fun s : ℝ => H i+s) (𝓝 0) (𝓝 (H i)) := by
      simpa only [id_eq,add_zero] using (tendsto_const_nhds (x := H i)).add (tendsto_id (x := 𝓝 (0:ℝ)))
    have lim := ((L.lipschitz zero_le_one lc).continuous.tendsto _).comp shift
    filter_upwards [((tendsto_const_nhds.sub lim).const_mul (sign i)).eventually_const_lt pos] with s gap
    exact ⟨_,_,right _,left _,gap⟩
  · intro s sp
    have rl := R.intercept_atBot rc zero_le_one cpp dp tailp
    have ll := (L.intercept_atBot lc zero_le_one cmp dp tailm).comp (tendsto_atBot_add_const_right atBot s tendsto_id)
    have q : 0<s/4 := by positivity
    filter_upwards [rl.abs.eventually_lt_const (by simpa only [abs_zero] using q : |(0:ℝ)|<s/4),
      ll.abs.eventually_lt_const (by simpa only [abs_zero] using q : |(0:ℝ)|<s/4)] with h hr hl
    refine ⟨_,_,right h,left (h+s),hr,hl,?_⟩
    change |R.intercept h-h|<s/4 at hr
    change |L.intercept (h+s)-(h+s)|<s/4 at hl
    linarith [(abs_lt.mp hr).2,(abs_lt.mp hl).1]

theorem SignedIncomingHits.shifts {P : ℝ[X]} {v s d : ℝ} (A : SignedIncomingHits P v s)
    (dvd : X^2∣P) (dp : 2<d) (tail : ∀ σ : ℝ, σ=1 ∨ σ= -1 → ∃ c>0, ∃ K : ℝ, ∀ r≥K, c*r^d≤P.eval (σ*r))
    {ω : ℝ} : ∀ᶠ t : ℝ in 𝓝[>] 0, ShiftedIncomingHits P v (ω*t) s := by
  have all := (finite_incoming_shifts dvd dp tail (fun _ : Unit => v) (fun _ => s) (fun _ => A)).1
  have shift : Tendsto (fun t : ℝ => ω*t) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := ω)).mul (tendsto_id (x := 𝓝 (0:ℝ)))).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0) (a := 0))
  exact (shift.eventually all).mono fun _ h => h ()

theorem SignedPositiveHits.incoming {P : ℝ[X]} {h so si : ℝ} (hits : SignedPositiveHits P h so si) :
    SignedIncomingHits P h si := by
  obtain ⟨_,_,r,l,_,_,rm,lm,_,strict⟩ := hits
  exact ⟨r,l,rm,lm,strict⟩

end SparseLienard
