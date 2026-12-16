import Progress
namespace AGlob.Entry
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- Two trajectories bounded on the same set and agreeing at time zero
    agree both before and after the crossing. -/
theorem orbit_unique {b : ℝ} {x y : ℝ → Pt} (dx : orbit b x) (dy : orbit b y)
    (init : x 0 = y 0) {K : ℝ} (hk : 1 ≤ K)
    (bx : ∀ t, ‖x t‖ ≤ K) (byy : ∀ t, ‖y t‖ ≤ K) : x = y := by
  let L := 30*K+4
  have lp : 0 < L := by unfold L; linarith
  let E := {t | x t = y t}
  have cx : Continuous x := continuous_iff_continuousAt.mpr (fun t => (dx t).continuousAt)
  have cy : Continuous y := continuous_iff_continuousAt.mpr (fun t => (dy t).continuousAt)
  have ce : IsClosed E := isClosed_eq cx cy
  have op : IsOpen E := by
    apply Metric.isOpen_iff.mpr
    intro t ht
    change x t = y t at ht
    refine ⟨1/L,by positivity,?_⟩
    intro u hu
    obtain ⟨v,hv,mx⟩ := (isCompact_Icc (a:=min t u) (b:=max t u)).exists_isMaxOn
      ⟨t,left_mem_uIcc⟩ (cx.sub cy).norm.continuousOn
    let B := ‖x v-y v‖
    have bd (s : ℝ) (hs : s ∈ uIcc t u) : ‖rhs b (x s)-rhs b (y s)‖ ≤ L*B :=
      (rhs_lip b hk (bx s) (byy s)).trans (mul_le_mul_of_nonneg_left (mx hs) lp.le)
    have mv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f:=fun s => x s-y s) (f':=fun s => rhs b (x s)-rhs b (y s))
      (fun s _ => ((dx s).sub (dy s)).hasDerivWithinAt)
      bd (convex_uIcc t u) left_mem_uIcc hv
    rw [ht,sub_self,sub_zero] at mv
    have sh := Real.dist_le_of_mem_uIcc (show v ∈ uIcc t u from hv) left_mem_uIcc
    rw [dist_comm t u,dist_eq_norm] at sh
    have vl := (lt_div_iff₀ lp).mp (sh.trans_lt (Metric.mem_ball.mp hu))
    have no : B ≤ 0 := by
      by_contra! h
      have l : B ≤ L*B*‖v-t‖ := mv
      linarith only [l,mul_lt_mul_of_pos_right vl h]
    exact sub_eq_zero.mp (norm_le_zero_iff.mp ((mx right_mem_uIcc).trans no))
  have all := (show IsClopen E from ⟨ce,op⟩).eq_univ ⟨0,init⟩
  exact funext (fun t => show t ∈ E from all.symm ▸ mem_univ t)

theorem orbit_period {b T : ℝ} {z : ℝ → Pt} (dz : orbit b z)
    (ret : z T = z 0) {K : Set Pt} (compact : IsCompact K) (hz : ∀ v, z v ∈ K) :
    ∀ t, z (t+T) = z t := by
  obtain ⟨R,hr⟩ := compact.bddAbove_image continuous_norm.continuousOn
  have h (t : ℝ) : ‖z t‖ ≤ max R 1 := (hr ⟨z t,hz t,rfl⟩).trans (le_max_left _ _)
  have e := orbit_unique (x:=fun s => z (s+T)) (fun s => (dz _).comp_add_const s T)
    dz (by simpa using ret) (le_max_right R 1) (fun s => h (s+T)) h
  exact congrFun e

theorem state_inj {b : ℝ} (hp : 0 < b) (hu : b < 1) : Function.Injective (state b) := by
  intro x y e
  have h (i : Fin 4) := congrFun e i
  funext i
  have p := pw_pos hp
  have q := qw_pos hp hu.le
  fin_cases i
  · exact mul_left_cancel₀ p.ne' (h 0)
  · exact mul_left_cancel₀ q.ne' (h 1)
  · exact mul_left_cancel₀ q.ne' (h 2)
  · exact mul_left_cancel₀ q.ne' (add_left_cancel (show physW b x = physW b y from h 3))

theorem above_not_static {b : ℝ} {u : Pt} (bp : 0 < b) (bu : b < 1)
    (xp : 0 < u 0) (high : 1 < u 1) : flow b u ≠ 0 := by
  intro e
  have a : u 0 * gain b u = 0 := congrFun e 0
  have g := (mul_eq_zero.mp a).resolve_left xp.ne'
  have y : fy b u = 0 := congrFun e 1
  have z : u 1 = u 2 := sub_eq_zero.mp (mul_left_cancel₀ ee_pos.ne'
    (show ee*(u 1-u 2) = ee*0 by rw [mul_zero]; exact congrFun e 2))
  have r : u 1 = u 3 := sub_eq_zero.mp (mul_left_cancel₀ ff_pos.ne'
    (show ff*(u 1-u 3) = ff*0 by rw [mul_zero]; exact congrFun e 3))
  have q := qw_pos bp bu.le
  have p := pw_pos bp
  have less : u 0 < 1 := by
    unfold gain ell kon at g
    rw [← z,← r] at g
    apply lt_of_mul_lt_mul_left _ p.le
    linarith only [g,mul_pos (mul_pos q (add_pos (add_pos zero_lt_one kk_pos) mm_pos))
      (sub_pos.mpr high)]
  have ly : 1-b+b*u 1 < u 1 := by linarith only [mul_pos (sub_pos.mpr bu) (sub_pos.mpr high)]
  have uq : 0 < u 1 := zero_lt_one.trans high
  have ly0 : 0 < 1-b+b*u 1 := add_pos (sub_pos.mpr bu) (mul_pos bp uq)
  unfold fy at y
  rw [← z,← r] at y
  have v := mul_lt_mul_of_pos_left
    (lt_trans (mul_lt_of_lt_one_left ly0 less) ly) (add_pos dd_pos q)
  linarith only [v,y,mul_pos (mul_pos q (sub_pos.mpr high)) uq]

/-- The outstanding entry checks (groups 3 and 4). -/
def EntryTests (b : ℝ) : Prop :=
  ∀ m a, Kept m a → ∀ r s t, a.contains b r s t → Range m b r →
    ∀ z : ℝ → Pt, z 0 = input m b r s t →
    (∀ v, HasDerivAt z (field m b r (z v)) v) →
    ∃ τ : ℝ, 0 < τ ∧ ∃ p, intermediate b p ∧ decode m b r (z τ) = embedPeak b p

open Bio.oncolytic_virotherapy_abernathy_conjecture

theorem fixed_peak_cycle {b : ℝ} {y : ℝ → Pt} (w : Wide b y)
    (nt : ¬ Tendsto y atTop (𝓝 unit4))
    {p : Section} (high : 0 < p.1) (mem : embedPeak b p ∈ state b '' omega4 y)
    (ret : returns b p p) :
    ∃ T : ℝ, 0 < T ∧ ∃ z : ℝ → Pt, state b (z 0) = embedPeak b p ∧
      (∀ t, z (t+T) = z t) ∧ flow b (z 0) ≠ 0 ∧
      (∀ t, z t ∈ omega4 y ∧ HasDerivAt z (flow b (z t)) t ∧ InPosOrthant (physical b (z t))) := by
  obtain ⟨u,hu,eu⟩ := mem
  obtain ⟨z,init,hz⟩ := whole w hu
  let f := fun t => state b (z t)
  have df : orbit b f := fun t =>
    chart_deriv_at (m:=.up) (r:=0) w.hp (by simp) (hz t).2
  have start : f 0 = embedPeak b p := by unfold f; rw [init,eu]
  obtain ⟨T,ht,tend⟩ := ret f df start
  have cyc := orbit_period df (tend.trans start.symm)
    (w.omega_compact.image (chart_cont .up b 0)) (fun t => ⟨_,(hz t).1,rfl⟩)
  have q := qw_pos w.hp w.hu.le
  have top : 1 < z 0 1 := by
    have e : qw b*z 0 1 = qw b+p.1 := congrFun start 1
    exact (mul_lt_mul_iff_right₀ q).mp (by linarith only [e,high])
  refine ⟨T,ht,z,start,fun t => state_inj w.hp w.hu (cyc t),
    above_not_static w.hp w.hu (w.away _ (hz 0).1) top,?_⟩
  obtain ⟨lo,_,hi,_,lp,_,_,_,_,bd⟩ := w.crossing nt
  intro t
  obtain ⟨a,d⟩ := hz t
  have filt := w.filters bd _ a
  have zp : ∀ i : Fin 4, 0 < z t i := by
    intro i
    fin_cases i
    · exact w.away _ a
    · exact lp.trans_le (bd _ a).1
    · exact lp.trans_le filt.1.1
    · exact lp.trans_le filt.2.1
  refine ⟨a,d,?_⟩
  intro i
  apply add_pos_of_pos_of_nonneg (mul_pos (scale_pos w.hp w.hu.le i) (zp i))
  fin_cases i <;> simp [offsetX]
  exact (div_pos (nw_pos w.hp.le w.hu) ff_pos).le

/-- Conditional bridge to a genuine, nonconstant positive periodic
    solution of the original equations inside the original omega-limit set.
    No assertion of attraction is part of this theorem. -/
theorem cycle_in_limit {b : ℝ} (hb : 0.87899 ≤ b) (hu : b < 1)
    {x : ℝ → State} (hs : IsSolution (nw b) x) (h0 : 0 < U (x 0))
    (nt : ¬ Tendsto x atTop (𝓝 (eq4 b)))
    {W : Window} {P : Section → Section} {d : Section → Section → ℝ}
    (entry : EntryTests b) (checks : ReturnTests b W P d) :
    ∃ p ∈ W.core, P p = p ∧ (∀ q ∈ W.core, P q = q → q = p) ∧
    ∃ T : ℝ, 0 < T ∧ ∃ g : ℝ → State,
      state b (normX b (g 0)) = embedPeak b p ∧
      IsSolution (nw b) g ∧ (∀ t, g (t+T) = g t) ∧
      Bio.oncolytic_virotherapy_abernathy_conjecture.rhs (nw b) (g 0) ≠ 0 ∧
      (∀ t, InPosOrthant (g t) ∧ g t ∈ omega4 x ∧
       HasDerivAt g (Bio.oncolytic_virotherapy_abernathy_conjecture.rhs (nw b) (g t)) t) := by
  let y := fun v => normX b (x v)
  have bp : 0 < b := by linarith
  have w : Wide b y := wide_arc bp hu hs h0
  have back : physical b ∘ y = x := funext (fun t => physical_norm bp hu.le (x t))
  have hn : ¬ Tendsto y atTop (𝓝 unit4) := by
    intro h
    apply nt
    rw [← back]
    exact ((physical_cont b).tendsto unit4).comp h
  obtain ⟨m,a,k,r,s,t,mem,ran,v,init,dv,hv,_⟩ := complete_entry hb hu hs h0 nt
  obtain ⟨τ,_,p,hp,e⟩ := entry m a k r s t mem ran v init dv
  have hit : embedPeak b p ∈ state b '' omega4 y := e ▸ hv τ
  obtain ⟨q,hq,mq,fixed,unique⟩ := checks.fixed_in_limit w hp hit
  have rt := checks.cycle q hq
  rw [fixed] at rt
  obtain ⟨T,ht,z,anchor,per,nonstat,hz⟩ :=
    fixed_peak_cycle w hn (checks.positive.trans_le hq.1.1) mq rt
  let g := physical b ∘ z
  have dg (v : ℝ) : HasDerivAt g
      (Bio.oncolytic_virotherapy_abernathy_conjecture.rhs (nw b) (g v)) v := by
    apply hasDerivAt_pi.mpr
    intro i
    change HasDerivAt (fun t => physical b (z t) i)
      (Bio.oncolytic_virotherapy_abernathy_conjecture.rhs (nw b) (physical b (z v)) i) v
    rw [scale_field bp]
    exact ((hasDerivAt_pi.mp (hz v).2.1 i).const_mul (scaleX b i)).add_const (offsetX b i)
  refine ⟨q,hq,fixed,unique,T,ht,g,?_,⟨fun v _ i => ((hz v).2.2 i).le,
    fun v _ => (dg v).hasDerivWithinAt⟩,fun v => congrArg (physical b) (per v),?_,?_⟩
  · have inv : normX b (g 0) = z 0 := by
      funext i
      change (scaleX b i*z 0 i + offsetX b i - offsetX b i)/scaleX b i = z 0 i
      rw [add_sub_cancel_right,mul_div_cancel_left₀ _ (scale_pos bp hu.le i).ne']
    rw [inv,anchor]
  · intro h
    apply nonstat
    funext i
    have eq := scale_field bp (z 0) i
    exact (mul_eq_zero.mp (eq.symm.trans (congrFun h i))).resolve_left
      (scale_pos bp hu.le i).ne'
  · intro v
    refine ⟨(hz v).2.2,?_,dg v⟩
    have cl : MapClusterPt (z v) atTop y := (hz v).1
    have im := cl.continuousAt_comp (physical_cont b).continuousAt
    rw [back] at im
    exact im

end
end AGlob.Entry
#print axioms AGlob.Entry.orbit_unique
#print axioms AGlob.Entry.fixed_peak_cycle
#print axioms AGlob.Entry.cycle_in_limit
