import Trapping
namespace AGlob.Entry
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

def coords (b : ℝ) (x : Pt) : Section :=
  (peakA b x,peakS b x - profileS b (peakA b x),peakJ b x - profileJ b (peakA b x))

def event (b : ℝ) (x : Pt) := rhs b x 1

/-- Derivative of the event function along the ODE in physical section coordinates. -/
def acceleration (b : ℝ) (x : Pt) :=
  let v := rhs b x
  gg*(x 3*v 0+x 0*v 3) - (dd+x 2)*v 1 - x 1*v 2

variable {b : ℝ} {p : Section} {x : Pt}

theorem event_cont (b : ℝ) : Continuous (event b) :=
  (continuous_apply 1).comp (field_cont .up b 0)

theorem event_deriv {g : ℝ → Pt} (a : orbit b g) (t : ℝ) :
    HasDerivAt (fun v => event b (g v)) (acceleration b (g t)) t := by
  have d := hasDerivAt_pi.mp (a t)
  apply ((((d 3).const_mul gg).fun_mul (d 0)).sub
    (((d 2).const_add dd).fun_mul (d 1))).congr_deriv
  unfold acceleration
  ring

theorem event_embed (wp : 0 < embedPeak b p 3) : event b (embedPeak b p) = 0 := by
  let y := embedPeak b p
  have u : y 0 = (dd+y 2)*y 1/(gg*y 3) := rfl
  change gg*y 3*y 0-(dd+y 2)*y 1 = 0
  rw [u,mul_div_cancel₀ _ (mul_pos gg_pos wp).ne',sub_self]

theorem embed_coords (hb : 0.87899 ≤ b) (hu : b < 1)
    (pa : 0 < peakA b x) (wp : 0 < x 3) (stat : event b x = 0) :
    embedPeak b (coords b x) = x := by
  simp only [embedPeak,coords,sub_add_cancel]
  exact reconstruct hb hu pa wp stat

theorem coords_embed (hb : 0.87899 ≤ b) (hu : b < 1) (pa : 0 < p.1) :
    coords b (embedPeak b p) = p := by
  obtain ⟨_,q,_,h,eq⟩ := param_bounds hb hu
  let s := p.2.1 + profileS b p.1
  let j := p.2.2 + profileJ b p.1
  let z := embedPeak b p
  have a : peakA b z = p.1 := add_sub_cancel_left _ _
  have y : z 1 = qw b + p.1 := rfl
  have Z : z 2 = qw b+p.1*(1-s) := rfl
  have W : z 3 = vR b + p.1*(1-j*(vR b+p.1)) := rfl
  have S : peakS b z = s := by
    rw [peakS,a,div_eq_iff pa.ne',y,Z]; ring
  have hl : 0 < z 1+shiftQ b := by linarith only [q.1,h.1,y,pa]
  have J : peakJ b z = j := by
    rw [peakJ,a,div_eq_iff (mul_pos pa hl).ne',y,W,eq]; ring
  change coords b z = p
  rw [coords,a,S,J]
  simp [s,j]

theorem coords_cont (hb : 0.87899 ≤ b) (hu : b < 1) (pa : 0 < peakA b x) :
    ContinuousAt (coords b) x := by
  obtain ⟨_,q,_,h,_⟩ := param_bounds hb hu
  have l : 0 < x 1+shiftQ b := by unfold peakA at pa; linarith only [q.1,h.1,pa]
  have s : 0 < peakA b x + 2 := by linarith
  unfold coords peakS peakJ profileS profileJ
  have proj (i : Fin 4) : ContinuousAt (fun z : Pt => z i) x := (continuous_apply i).continuousAt
  have ca : ContinuousAt (peakA b) x := (proj 1).sub continuousAt_const
  have cy : ContinuousAt (fun z => 2 * peakA b z / (peakA b z+2)) x :=
    (continuousAt_const.mul ca).div (ca.add continuousAt_const) s.ne'
  refine ca.prodMk_nhds ((ContinuousAt.sub ?_ ?_).prodMk_nhds (ContinuousAt.sub ?_ ?_))
  · exact ((proj 1).sub (proj 2)).div ca pa.ne'
  · dsimp only; fun_prop
  · exact (((proj 1).add continuousAt_const).sub (proj 3)).div
      (ca.mul ((proj 1).add continuousAt_const)) (mul_pos pa l).ne'
  · dsimp only; fun_prop

theorem section_near (hb : 0.87899 ≤ b) (hu : b < 1)
    (pa : 0 < p.1) (wp : 0 < embedPeak b p 3) {U : Set Section} (pu : U ∈ 𝓝 p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z, dist z (embedPeak b p) < δ → event b z = 0 →
      ∃ q ∈ U, z = embedPeak b q := by
  have ha : 0 < peakA b (embedPeak b p) := by
    change 0 < qw b + p.1 - qw b
    linarith
  have coord := coords_cont hb hu ha
  have hu' : U ∈ 𝓝 (coords b (embedPeak b p)) := by rwa [coords_embed hb hu pa]
  have cap : Continuous (peakA b) := by unfold peakA; fun_prop
  have cm : ∀ᶠ z in 𝓝 (embedPeak b p), coords b z ∈ U := coord.preimage_mem_nhds hu'
  have near : ∀ᶠ z in 𝓝 (embedPeak b p),
      coords b z ∈ U ∧ 0 < peakA b z ∧ 0 < z 3 :=
    cm.and
      ((cap.continuousAt.eventually (lt_mem_nhds ha)).and
        ((continuous_apply 3).continuousAt.eventually (lt_mem_nhds wp)))
  obtain ⟨δ,hd,w⟩ := Metric.eventually_nhds_iff.mp near
  exact ⟨δ,hd,fun z hz e => ⟨_,(w hz).1,(embed_coords hb hu (w hz).2.1 (w hz).2.2 e).symm⟩⟩

theorem strict_crossing {f : ℝ → ℝ} {D T ρ : ℝ}
    (ht : 0 < T) (hr : 0 < ρ) (zero : f T = 0) (der : HasDerivAt f D T)
    (neg : D < 0) :
    ∃ l u, 0 < l ∧ l < T ∧ T < u ∧ T-ρ < l ∧ u < T+ρ ∧ 0 < f l ∧ f u < 0 := by
  obtain ⟨le,ri⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp der
  obtain ⟨l,⟨pl,lt⟩,sl⟩ := ((show ∀ᶠ v in 𝓝[<] T, v ∈ Ioo (max 0 (T-ρ)) T from
    Ioo_mem_nhdsLT (max_lt ht (by linarith))).and (le.eventually (gt_mem_nhds neg))).exists
  obtain ⟨u,⟨tu,small⟩,su⟩ := ((show ∀ᶠ v in 𝓝[>] T, v ∈ Ioo T (T+ρ) from
    Ioo_mem_nhdsGT (by linarith)).and (ri.eventually (gt_mem_nhds neg))).exists
  change slope f T l < 0 at sl
  change slope f T u < 0 at su
  rw [slope_comm,slope_def_field,zero,div_lt_iff₀ (sub_pos.mpr lt)] at sl
  rw [slope_def_field,zero,div_lt_iff₀ (sub_pos.mpr tu)] at su
  exact ⟨l,u,(max_lt_iff.mp pl).1,lt,tu,(max_lt_iff.mp pl).2,small,by linarith,by linarith⟩

/-- A nearby forward solution crosses the stationary section again,
    in an arbitrary prescribed neighbourhood of the reference peak. -/
theorem capture {g : ℝ → Pt} {T ε : ℝ} (hb : 0.87899 ≤ b) (hu : b < 1)
    (pa : 0 < p.1) (wp : 0 < embedPeak b p 3)
    (dg : orbit b g) (ht : 0 < T) (hit : g T = embedPeak b p)
    (down : acceleration b (embedPeak b p) < 0)
    {U : Set Section} (pu : U ∈ 𝓝 p) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, Ahead b x → dist (x 0) (g 0) < δ →
       ∃ v : ℝ, 0 < v ∧ (∀ t ∈ Icc 0 v, dist (x t) (g t) < ε) ∧
         ∃ q ∈ U, x v = embedPeak b q := by
  obtain ⟨R,hr,sectional⟩ := section_near hb hu pa wp pu
  obtain ⟨ρ,hρ,close⟩ := Metric.continuousAt_iff.mp (dg T).continuousAt _ (half_pos hr)
  have st : event b (g T) = 0 := hit.symm ▸ event_embed wp
  have dn : acceleration b (g T) < 0 := by rwa [hit]
  obtain ⟨l,u,pl,lt,tu,ll,uu,sl,su⟩ := strict_crossing
    (f:=fun t => event b (g t)) ht hρ st (event_deriv dg T) dn
  have left : ∀ᶠ z in 𝓝 (g l), 0 < event b z :=
    (event_cont b).continuousAt.eventually (lt_mem_nhds sl)
  have right : ∀ᶠ z in 𝓝 (g u), event b z < 0 :=
    (event_cont b).continuousAt.eventually (gt_mem_nhds su)
  obtain ⟨L,hL,left'⟩ := Metric.eventually_nhds_iff.mp left
  obtain ⟨D,hD,right'⟩ := Metric.eventually_nhds_iff.mp right
  let B := min (min L D) (min ε (R/2))
  have bn : 0 < B := lt_min (lt_min hL hD) (lt_min he (half_pos hr))
  obtain ⟨δ,pδ,track⟩ := (dg.ahead.walk u).shadow bn
  refine ⟨δ,pδ,?_⟩
  intro x a near
  have run := track x (a.walk u) near
  have pu' := pl.trans (lt.trans tu)
  have sl' := left' ((run l ⟨pl.le,(lt.trans tu).le⟩).trans_le
    ((min_le_left _ _).trans (min_le_left _ _)))
  have su' := right' ((run u ⟨pu'.le,le_rfl⟩).trans_le
    ((min_le_left _ _).trans (min_le_right _ _)))
  have ce : ContinuousOn (fun s => event b (x s)) (Icc l u) :=
    (event_cont b).comp_continuousOn ((a.walk u).cont.mono (Icc_subset_Icc_left pl.le))
  obtain ⟨v,hv,ev⟩ := intermediate_value_Icc' (lt.trans tu).le ce
    (show (0:ℝ) ∈ Icc _ _ from ⟨su'.le,sl'.le⟩)
  have pv := pl.trans_le hv.1
  refine ⟨v,pv,fun t ht' => (run t ⟨ht'.1,ht'.2.trans hv.2⟩).trans_le
    ((min_le_right _ _).trans (min_le_left _ _)),sectional _ ?_ ev⟩
  have ctr := close (x:=v) (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hv.1,hv.2])
  rw [hit] at ctr
  have half : dist (x v) (g v) < R/2 :=
    (run v ⟨pv.le,hv.2⟩).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  exact (dist_triangle _ (g v) _).trans_lt (by linarith only [half,ctr])
end
end AGlob.Entry
#print axioms AGlob.Entry.capture
