import Patch
namespace AGlob.Entry
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- A particular return and the local error budget used to isolate the
    event on its left. No estimate past the end of the walk is needed. -/
def Timed (b : ℝ) (p q : Section) (T : ℝ) : Prop :=
  T ∈ Icc (1:ℝ) 40 ∧ ∃ x, Walk b x T ∧ x 0 = embedPeak b p ∧ x T = embedPeak b q ∧
    ∃ L : ℝ, 0 ≤ L ∧ acceleration b (x T) + 0.00199 * L < 0 ∧
      ∀ t ∈ Ioo (T-0.00199) T, acceleration b (x t) - acceleration b (x T) ≤ (T-t) * L

variable {b T S : ℝ} {p q r : Section} {a : Band}

theorem Timed.leg (h : Timed b p q T) : Leg b p q := by
  obtain ⟨ht,x,w,i,e,_⟩ := h
  exact ⟨T,ht,x,w,i,e⟩

theorem Walk.event_anti {x : ℝ → Pt} (w : Walk b x T) (ht : 1 ≤ T)
    (neg : ∀ t ∈ Ioo (T-0.00199) T, acceleration b (x t) < 0) :
    StrictAntiOn (fun t => event b (x t)) (Icc (T-0.00199) T) := by
  have sub : Icc (T-0.00199) T ⊆ Icc (0:ℝ) T := Icc_subset_Icc_left (by linarith)
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    ((event_cont b).comp_continuousOn (w.cont.mono sub))
  intro t m
  rw [interior_Icc] at m
  have u : 0 < t := by linarith only [m.1,ht]
  have dt := (w t ⟨u.le,m.2.le⟩).hasDerivAt (Icc_mem_nhds u m.2)
  have d := hasDerivAt_pi.mp dt
  have deriv : HasDerivAt (event b ∘ x) (acceleration b (x t)) t := by
    apply ((((d 3).const_mul gg).fun_mul (d 0)).sub
      (((d 2).const_add dd).fun_mul (d 1))).congr_deriv
    unfold acceleration
    ring
  rw [deriv.deriv]
  exact neg t m

theorem Timed.exclude_earlier (h : Timed b p q T) (k : Timed b p r S)
    (eq : event b (embedPeak b q) = 0) (er : event b (embedPeak b r) = 0)
    (lt : T-S < 0.00199) : T ≤ S := by
  by_contra! st
  obtain ⟨ht,x,w,i,e,L,pos,margin,bd⟩ := h
  obtain ⟨hs,y,v,j,f,_⟩ := k
  have neg (t : ℝ) (m : t ∈ Ioo (T-0.00199) T) : acceleration b (x t) < 0 := by
    have le := mul_le_mul_of_nonneg_right (show T-t ≤ 0.00199 by linarith only [m.1]) pos
    linarith only [bd t m,margin,le]
  have sub : Icc (0:ℝ) S ⊆ Icc 0 T := Icc_subset_Icc_right st.le
  have u : Walk b x S := fun t m => (w t (sub m)).mono sub
  have same := u.unique v (i.trans j.symm) (right_mem_Icc.mpr (zero_le_one.trans hs.1))
  have no := w.event_anti ht.1 neg ⟨by linarith only [lt],st.le⟩
    (right_mem_Icc.mpr (by linarith)) st
  change event b (x T) < event b (x S) at no
  rw [e,eq,same,f,er] at no
  exact lt_irrefl _ no

theorem Timed.same (hb : 0.87899 ≤ b) (hu : b < 1)
    (h : Timed b p q T) (k : Timed b p r S)
    (hq : peakDomain q) (hr : peakDomain r)
    (lt : |T-S| < 0.00199) : T = S ∧ q = r := by
  have eq := (peak_domain_sign hb hu hq).2.1
  have er := (peak_domain_sign hb hu hr).2.1
  obtain ⟨ts,st⟩ := abs_sub_lt_iff.mp lt
  have e := le_antisymm (h.exclude_earlier k eq er ts) (k.exclude_earlier h er eq st)
  subst S
  obtain ⟨ht,x,w,i,ex,_⟩ := h
  obtain ⟨_,y,v,j,ey,_⟩ := k
  have endpt := w.unique v (i.trans j.symm) (right_mem_Icc.mpr (zero_le_one.trans ht.1))
  rw [ex,ey] at endpt
  have c := congrArg (coords b) endpt
  rw [coords_embed hb hu hq.1.1,coords_embed hb hu hr.1.1] at c
  exact ⟨rfl,c⟩

/-- Agreement at a single test point suffices for an entire connected
    overlap, including lower-dimensional faces. -/
theorem match_on_overlap {X : Type} [TopologicalSpace X] {K : Set X}
    (conn : IsPreconnected K) {u v : X → ℝ} (cu : ContinuousOn u K) (cv : ContinuousOn v K)
    (iso : ∀ x ∈ K, |u x - v x| < 0.00199 → u x = v x)
    (corner : ∃ x ∈ K, |u x - v x| < 0.00191) : EqOn u v K := by
  obtain ⟨x,hx,small⟩ := corner
  have equal := iso x hx (by linarith only [small])
  intro y hy
  by_contra no
  have big : 0.00199 ≤ |u y - v y| := le_of_not_gt (fun e => no (iso y hy e))
  have cont : ContinuousOn (fun p => |u p - v p|) K := (cu.sub cv).abs
  obtain ⟨z,hz,val⟩ := conn.intermediate_value hx hy cont (show (0.001:ℝ) ∈
    Icc |u x - v x| |u y - v y| from ⟨by rw [equal]; norm_num,by linarith only [big]⟩)
  change |u z - v z| = 0.001 at val
  have e := iso z hz (by rw [val]; norm_num)
  rw [e] at val
  norm_num at val

/-- The centers of the time enclosures can be continuous even if no
    regularity of the selected roots has been established. A gap between
    possible time differences suffices to glue the exact roots. -/
def TimeModel {X : Type} [TopologicalSpace X] (K : Set X) (u : X → ℝ) : Prop :=
  ∃ f : X → ℝ, ContinuousOn f K ∧ ∀ x ∈ K, |f x-u x| ≤ 0.00046

theorem TimeModel.mono {X : Type} [TopologicalSpace X] {K L : Set X} {u : X → ℝ}
    (h : TimeModel K u) (sub : L ⊆ K) : TimeModel L u := by
  obtain ⟨f,c,bound⟩ := h
  exact ⟨f,c.mono sub,fun _ m => bound _ (sub m)⟩

theorem match_models {X : Type} [TopologicalSpace X] {K : Set X}
    (conn : IsPreconnected K) {u v : X → ℝ} (cu : TimeModel K u) (cv : TimeModel K v)
    (iso : ∀ x ∈ K, |u x - v x| < 0.00199 → u x = v x)
    (corner : ∃ x ∈ K, |u x - v x| < 0.00191) : EqOn u v K := by
  obtain ⟨f,cf,ef⟩ := cu
  obtain ⟨g,cg,eg⟩ := cv
  have far (x : X) (m : x ∈ K) (near : |f x-g x| ≤ 0.001) : u x = v x := by
    apply iso x m
    obtain ⟨l,r⟩ := abs_le.mp (ef x m)
    obtain ⟨j,k⟩ := abs_le.mp (eg x m)
    obtain ⟨a,b⟩ := abs_le.mp near
    apply abs_lt.mpr; constructor <;> linarith
  have close (x : X) (m : x ∈ K) (e : u x = v x) : |f x-g x| < 0.001 := by
    obtain ⟨l,r⟩ := abs_le.mp (ef x m)
    obtain ⟨j,k⟩ := abs_le.mp (eg x m)
    apply abs_lt.mpr; constructor <;> linarith
  obtain ⟨x,hx,test⟩ := corner
  have first := close x hx (iso x hx (by linarith only [test]))
  intro y hy
  apply far y hy
  by_contra! big
  obtain ⟨z,hz,val⟩ := conn.intermediate_value hx hy (cf.sub cg).abs
    (show (0.001:ℝ) ∈ Icc |f x-g x| |f y-g y| from ⟨first.le,big.le⟩)
  change |f z-g z| = 0.001 at val
  exact (close z hz (far z hz val.le)).ne val
end
end AGlob.Entry
#print axioms AGlob.Entry.Timed.same
#print axioms AGlob.Entry.match_on_overlap
#print axioms AGlob.Entry.match_models
