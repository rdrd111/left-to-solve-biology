import Transfer
namespace AGlob.Entry
open Bio.oncolytic_virotherapy_abernathy_conjecture Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

def chart (m : Mode) (b r : ℝ) (x : Pt) : Pt :=
  match m with
  | .up => state b x
  | .low => fun i => (state b x i-center b i)/amp b r

def field (m : Mode) (b r : ℝ) : Pt → Pt :=
  match m with
  | .up => rhs b
  | .low => scaled b (amp b r)

theorem state_d {b : ℝ} {y : ℝ → Pt} (w : Wide b y) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun u => state b (y u)) (rhs b (state b (y v))) v := by
  apply hasDerivAt_pi.mpr
  intro i
  rw [rhs_state w.hp]
  have h := hasDerivAt_pi.mp (w.deriv v hv) i
  fin_cases i
  · exact h.const_mul (pw b)
  · exact h.const_mul (qw b)
  · exact h.const_mul (qw b)
  · exact (h.const_mul (qw b)).const_add (shiftQ b)

theorem chart_d {m : Mode} {b r : ℝ} {y : ℝ → Pt} (w : Wide b y)
    (pa : m = .low → 0 < amp b r) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun u => chart m b r (y u))
      (field m b r (chart m b r (y v))) v := by
  cases m with
  | up => exact state_d w hv
  | low =>
    have p := (pa rfl).ne'
    have rev : decode .low b r (chart .low b r (y v)) = state b (y v) := by
      funext i
      simp [decode,chart,mul_div_cancel₀ _ p]
    apply hasDerivAt_pi.mpr
    intro i
    apply (((hasDerivAt_pi.mp (state_d w hv) i).sub_const (center b i)).div_const
      (amp b r)).congr_deriv
    have e := rhs_scaled w.hp r (chart .low b r (y v)) i
    rw [rev] at e
    rw [e,mul_div_cancel_left₀ _ p]
    rfl

theorem chart_cont (m : Mode) (b r : ℝ) : Continuous (chart m b r) := by
  have hc : Continuous (state b) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [state,Uc,physW] <;> fun_prop
  cases m with
  | up => exact hc
  | low =>
    apply continuous_pi
    intro i
    exact (((continuous_apply i).comp hc).sub continuous_const).div_const _

/-- Arbitrarily late visits to every neighbourhood of the prescribed
    initial value, in the coordinates used by the transport calculation. -/
theorem arc_entry {b : ℝ} (hb : 0.87899 ≤ b) (hu : b < 1)
    {x : ℝ → State} (hs : IsSolution (nw b) x) (h0 : 0 < U (x 0))
    (nt : ¬ Tendsto x atTop (𝓝 (eq4 b))) :
    ∃ m a, Kept m a ∧ ∃ r s t, a.contains b r s t ∧
      (m = .low → 0 < amp b r) ∧
      let y := fun v => chart m b r (normX b (x v))
      (∀ v, 0 < v → HasDerivAt y (field m b r (y v)) v) ∧
      (∀ S ∈ 𝓝 (input m b r s t), ∃ᶠ v in atTop, y v ∈ S) := by
  obtain ⟨m,a,k,z,hz,r,s,t,mem,_,e,h⟩ := transfer_entry hb hu hs h0 nt
  have p := fun hm => (h hm).1
  have w := wide_arc (by linarith : 0 < b) hu hs h0
  refine ⟨m,a,k,r,s,t,mem,p,fun _ hv => chart_d w p hv,?_⟩
  have rev : chart m b r z = input m b r s t := by
    cases m with
    | up => exact e
    | low =>
      funext i
      simp [chart,e,decode,mul_div_cancel_left₀ _ (p rfl).ne']
  intro S hS
  rw [← rev] at hS
  change MapClusterPt z atTop (fun v => normX b (x v)) at hz
  exact hz.frequently ((chart_cont m b r).continuousAt.preimage_mem_nhds hS)
end
end AGlob.Entry
#print axioms AGlob.Entry.arc_entry
