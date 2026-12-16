import Refinement
namespace AGlob.Entry
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- Simultaneous limits at all time offsets along one filter of late visits.
    This is essential: independently chosen cluster points need not a priori
    give a continuous curve. -/
theorem simultaneous {y : ℝ → Pt} {u : Pt} (hu : u ∈ omega4 y)
    (compact : ∃ B : Set Pt, IsCompact B ∧ ∀ t, 0 ≤ t → y t ∈ B) :
    ∃ (l : Filter ℝ) (z : ℝ → Pt), l.NeBot ∧ l ≤ atTop ∧ z 0 = u ∧
      ∀ t, Tendsto (fun v => y (v+t)) l (𝓝 (z t)) := by
  have := entryFilter_ne hu
  let f := Ultrafilter.of (entryFilter y u)
  have sub : (f : Filter ℝ) ≤ entryFilter y u := Ultrafilter.of_le _
  have top : (f : Filter ℝ) ≤ atTop := sub.trans inf_le_left
  obtain ⟨B,hB,mem⟩ := compact
  have limits (t : ℝ) : ∃ x, Tendsto (fun v => y (v+t)) f (𝓝 x) := by
    let g := fun v => y (v+t)
    have late : ∀ᶠ v in (f : Filter ℝ), g v ∈ B :=
      ((eventually_ge_atTop (-t)).filter_mono top).mono (fun v hv => mem _ (by linarith))
    obtain ⟨x,_,hx⟩ := hB.ultrafilter_le_nhds (f.map g)
      (by rw [Ultrafilter.coe_map,le_principal_iff]; exact late)
    exact ⟨x,hx⟩
  choose z hz using limits
  have at0 : Tendsto y f (𝓝 (z 0)) := by simpa using hz 0
  exact ⟨f,z,inferInstance,top,tendsto_nhds_unique at0
    (tendsto_comap.mono_left (sub.trans inf_le_right)),hz⟩

theorem limit_derivative {b : ℝ} {y z : ℝ → Pt} (w : Wide b y)
    {l : Filter ℝ} [l.NeBot] (top : l ≤ atTop)
    (lim : ∀ t, Tendsto (fun v => y (v+t)) l (𝓝 (z t))) (t : ℝ) :
    HasDerivAt z (flow b (z t)) t := by
  obtain ⟨C,hC,speed⟩ := w.bound_speed
  rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hp
  obtain ⟨δ,hd,close⟩ := Metric.continuousAt_iff.mp
    ((flow_cont b).continuousAt (x:=z t)) ε hp
  filter_upwards [Metric.ball_mem_nhds t (div_pos (half_pos hd) hC)] with s hs
  have small : C*dist s t < δ/2 := by
    rw [mul_comm]
    exact (lt_div_iff₀ hC).mp hs
  apply le_of_tendsto (((lim s).sub (lim t)).sub_const ((s-t) • flow b (z t))).norm
  filter_upwards [(eventually_gt_atTop (-s)).filter_mono top,
    (eventually_gt_atTop (-t)).filter_mono top,
    Metric.tendsto_nhds.mp (lim t) (δ/2) (half_pos hd)] with v vs vt near
  have pos (q : ℝ) (hq : q ∈ uIcc t s) : 0 < v+q := by
    rcases mem_uIcc.mp hq with h|h <;> linarith only [vs,vt,h.1]
  let g := fun q : ℝ => y (v+q) - (q-t) • flow b (z t)
  let dg := fun q : ℝ => flow b (y (v+q)) - flow b (z t)
  have der (q : ℝ) (hq : q ∈ uIcc t s) : HasDerivAt g (dg q) q := by
    apply (((w.deriv _ (pos q hq)).comp_const_add v q).sub
      (((hasDerivAt_id' q).sub_const t).smul_const (flow b (z t)))).congr_deriv
    simp [dg]
  have bd (q : ℝ) (hq : q ∈ uIcc t s) : ‖dg q‖ ≤ ε := by
    rw [show dg q = _ from rfl,← dist_eq_norm]
    apply (close _).le
    apply (dist_triangle _ (y (v+t)) _).trans_lt
    have d := Real.dist_le_of_mem_uIcc hq (left_mem_uIcc (a:=t) (b:=s))
    rw [dist_comm t s] at d
    have h := speed _ _ (pos t left_mem_uIcc) (pos q hq)
    rw [add_sub_add_left_eq_sub,← Real.dist_eq] at h
    linarith only [h,near,small,mul_le_mul_of_nonneg_left d hC.le]
  have step := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=g) (f':=dg) (fun q hq => (der q hq).hasDerivWithinAt)
    bd (convex_uIcc t s) left_mem_uIcc right_mem_uIcc
  simpa [g,sub_right_comm] using step

/-- The orbit stays in the original omega-limit set at all times,
    including negative offsets. -/
theorem whole {b : ℝ} {y : ℝ → Pt} (w : Wide b y) {u : Pt} (hu : u ∈ omega4 y) :
    ∃ z : ℝ → Pt, z 0 = u ∧ ∀ t, z t ∈ omega4 y ∧ HasDerivAt z (flow b (z t)) t := by
  obtain ⟨l,z,ne,top,init,lim⟩ := simultaneous hu w.compact
  refine ⟨z,init,fun t => ⟨?_,limit_derivative w top lim t⟩⟩
  have shift : Tendsto (fun v => v+t) l atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.mono_left top)
  exact MapClusterPt.of_comp shift (lim t).mapClusterPt

theorem chart_deriv_at {m : Mode} {b r t : ℝ} {z : ℝ → Pt}
    (bp : 0 < b) (pa : m = .low → 0 < amp b r)
    (d : HasDerivAt z (flow b (z t)) t) :
    HasDerivAt (fun s => chart m b r (z s)) (field m b r (chart m b r (z t))) t := by
  have sd : HasDerivAt (fun s => state b (z s)) (rhs b (state b (z t))) t := by
    apply hasDerivAt_pi.mpr
    intro i
    rw [rhs_state bp]
    have h := hasDerivAt_pi.mp d i
    fin_cases i
    · exact h.const_mul (pw b)
    · exact h.const_mul (qw b)
    · exact h.const_mul (qw b)
    · exact (h.const_mul (qw b)).const_add (shiftQ b)
  cases m with
  | up => exact sd
  | low =>
    have p := (pa rfl).ne'
    have rev : decode .low b r (chart .low b r (z t)) = state b (z t) := by
      funext i
      simp [decode,chart,mul_div_cancel₀ _ p]
    apply hasDerivAt_pi.mpr
    intro i
    apply (((hasDerivAt_pi.mp sd i).sub_const (center b i)).div_const
      (amp b r)).congr_deriv
    have e := rhs_scaled bp r (chart .low b r (z t)) i
    rw [rev] at e
    rw [e,mul_div_cancel_left₀ _ p]
    rfl

open Bio.oncolytic_virotherapy_abernathy_conjecture

theorem complete_entry {b : ℝ} (hb : 0.87899 ≤ b) (hu : b < 1)
    {x : ℝ → State} (hs : IsSolution (nw b) x) (h0 : 0 < U (x 0))
    (nt : ¬ Tendsto x atTop (𝓝 (eq4 b))) :
    let K := omega4 (fun v => normX b (x v))
    ∃ m a, Kept m a ∧ ∃ r s t, a.contains b r s t ∧ Range m b r ∧
      ∃ z : ℝ → Pt, z 0 = input m b r s t ∧
        (∀ v, HasDerivAt z (field m b r (z v)) v) ∧
        (∀ v, decode m b r (z v) ∈ state b '' K) ∧
        (m = .low → ∀ v, -1 ≤ z v 1) := by
  obtain ⟨m,a,k,u,hk,r,s,t,mem,_,e,h⟩ := transfer_entry hb hu hs h0 nt
  have w := wide_arc (by linarith : 0 < b) hu hs h0
  obtain ⟨z,init,good⟩ := whole w hk
  have pos := fun hm => (h hm).1
  have ran := (kept_input hb hu k mem pos).1
  refine ⟨m,a,k,r,s,t,mem,ran,fun v => chart m b r (z v),?_,
    fun v => chart_deriv_at w.hp pos (good v).2,?_,?_⟩
  · simp only [init]
    cases m with
    | up => exact e
    | low =>
      funext i
      simp [chart,e,decode,mul_div_cancel_left₀ _ (pos rfl).ne']
  · intro v
    refine ⟨z v,(good v).1,?_⟩
    cases m with
    | up => rfl
    | low =>
      funext i
      simp [decode,chart,mul_div_cancel₀ _ (pos rfl).ne']
  · rintro rfl v
    have min := mul_le_mul_of_nonneg_left ((h rfl).2 _ (good v).1) (qw_pos w.hp hu.le).le
    have ey := congrFun e 1
    change qw b*u 1 = qw b + amp b r * (-1) at ey
    change -1 ≤ (qw b*z v 1-qw b)/amp b r
    rw [le_div_iff₀ (pos rfl)]
    linarith only [ey,min]

end
end AGlob.Entry
#print axioms AGlob.Entry.complete_entry
