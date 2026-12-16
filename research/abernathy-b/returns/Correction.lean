import Barriers
namespace AGlob.Entry
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- A residual smaller than the radius times a uniform slope margin
    locates one and only one zero in the correction interval. -/
theorem correct_event {f g : ℝ → ℝ} {r c : ℝ} (rp : 0 < r) (cp : 0 < c)
    (df : ∀ t, HasDerivAt f (g t) t)
    (err : |f r| < r*c) (slope : ∀ t ∈ Ioo 0 (2*r), g t ≤ -c) :
    ∃ t ∈ Ioo 0 (2*r), f t = 0 ∧ ∀ u ∈ Icc 0 (2*r), f u = 0 → u = t := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun t => (df t).continuousAt
  have rt : r < 2*r := by linarith
  obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope f g rp cf.continuousOn (fun t _ => df t)
  obtain ⟨y,hy,k⟩ := exists_hasDerivAt_eq_slope f g rt cf.continuousOn (fun t _ => df t)
  have ex := slope x ⟨hx.1,hx.2.trans rt⟩
  have ey := slope y ⟨rp.trans hy.1,hy.2⟩
  rw [e,sub_zero,div_le_iff₀ rp] at ex
  rw [k,div_le_iff₀ (sub_pos.mpr rt)] at ey
  have left : 0 < f 0 := by linarith only [ex,(abs_lt.mp err).1]
  have right : f (2*r) < 0 := by linarith only [ey,(abs_lt.mp err).2]
  obtain ⟨t,mt,zero⟩ := intermediate_value_Icc' (rp.trans rt).le cf.continuousOn
    (show (0:ℝ) ∈ Icc (f (2*r)) (f 0) from ⟨right.le,left.le⟩)
  have anti : StrictAntiOn f (Icc 0 (2*r)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) cf.continuousOn
    intro u hu
    rw [interior_Icc] at hu
    rw [(df u).deriv]
    exact (slope u hu).trans_lt (neg_neg_of_pos cp)
  exact ⟨t,⟨mt.1.lt_of_ne (by rintro rfl; exact left.ne zero.symm),
    mt.2.lt_of_ne (by rintro rfl; exact right.ne zero)⟩,zero,
    fun u hu e => anti.injOn hu mt (e.trans zero.symm)⟩

/-- Sufficient inequalities for a finite trajectory to hit a given
    part of the peak section. The time before the final slab is h. -/
def Landing (b : ℝ) (x : Pt) (G : Section → Prop) : Prop :=
  ∃ (h r c : ℝ) (A : Barrier),
    0 < h ∧ 0 < r ∧ 0 < c ∧ h + 2*r ≤ 40 ∧
    Route b h {x} (A.region 0) ∧ Inward b (2*r) A ∧
    (∀ y ∈ A.region r, |event b y| < r*c) ∧
    (∀ t ∈ Ioo 0 (2*r), ∀ y ∈ A.region t, acceleration b y ≤ -c) ∧
    (∀ t ∈ Ioo 0 (2*r), ∀ y ∈ A.region t, event b y = 0 →
      0 < peakA b y ∧ 0 < y 3 ∧ G (coords b y))

variable {b : ℝ} {G : Section → Prop} {x : Pt} {p : Section}

theorem Landing.hit (a : Landing b x G) (hb : 0.87899 ≤ b) (hu : b < 1)
    {z : ℝ → Pt} (dz : orbit b z) (start : z 0 = x) :
    ∃ T ∈ Ioo (0:ℝ) 40, ∃ q, G q ∧ z T = embedPeak b q := by
  obtain ⟨h,r,c,A,hp,rp,cp,last,go,trap,err,slope,out⟩ := a
  let y := fun t => z (t+h)
  have dy : orbit b y := dz.move h
  have beginY : y 0 ∈ A.region 0 := by
    unfold y; rw [zero_add]
    exact (go.sound dz start).2
  have mem := trap.stay dy beginY
  obtain ⟨t,ht,zero,_⟩ := correct_event rp cp (event_deriv dy)
    (err _ (mem r ⟨rp.le,by linarith⟩)) (fun s m => slope s m _ (mem s (Ioo_subset_Icc_self m)))
  obtain ⟨amp,pos,ok⟩ := out t ht _ (mem t (Ioo_subset_Icc_self ht)) zero
  exact ⟨t+h,⟨add_pos ht.1 hp,by linarith only [ht.2,last]⟩,coords b (y t),ok,
    (embed_coords hb hu amp pos zero).symm⟩

/-- The selected return is independent of the complete solution. The
    fallback is used only when there is no complete solution at p. -/
theorem Landing.to_return (a : Landing b (embedPeak b p) G) (hb : 0.87899 ≤ b)
    (hu : b < 1) (fallback : ∃ q, G q) : ∃ q, G q ∧ returns b p q := by
  by_cases ex : ∃ z, orbit b z ∧ z 0 = embedPeak b p
  · obtain ⟨z,dz,init⟩ := ex
    obtain ⟨T,ht,q,g,endpt⟩ := a.hit hb hu dz init
    refine ⟨q,g,?_⟩
    intro y dy e
    have same := (dy.ahead.walk T).unique (dz.ahead.walk T) (e.trans init.symm)
    exact ⟨T,ht.1,(same (right_mem_Icc.mpr ht.1.le)).trans endpt⟩
  obtain ⟨q,g⟩ := fallback
  exact ⟨q,g,fun z dz init => (ex ⟨z,dz,init⟩).elim⟩
end
end AGlob.Entry
#print axioms AGlob.Entry.correct_event
#print axioms AGlob.Entry.Landing.hit
#print axioms AGlob.Entry.Landing.to_return
