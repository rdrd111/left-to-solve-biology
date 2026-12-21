import Below
namespace AGlob.Entry
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

def fieldRate (b : ℝ) (z : Pt) : Pt :=
  let v := rhs b z
  ![v 0*(1-z 0-kon z)+z 0*(-v 0-kon v), acceleration b z,
    ee*(v 1-v 2),ff*(v 1-v 3)]

def eventSecond (b : ℝ) (z : Pt) : ℝ :=
  let v := rhs b z
  let w := fieldRate b z
  2*(gg*v 0*v 3-v 1*v 2)+gg*(z 3*w 0+z 0*w 3)-(dd+z 2)*w 1-z 1*w 2

variable {b t : ℝ} {y : ℝ → Pt}
theorem Ahead.eventRate (h : Ahead b y) (ht : 0 < t) :
    HasDerivAt (fun s => event b (y s)) (acceleration b (y t)) t := by
  have d := hasDerivAt_pi.mp ((h t ht.le).hasDerivAt (Ici_mem_nhds ht))
  apply ((((d 3).const_mul gg).fun_mul (d 0)).sub
    (((d 2).const_add dd).fun_mul (d 1))).congr_deriv
  unfold acceleration
  ring

theorem Ahead.second (h : Ahead b y) (ht : 0 < t) :
    HasDerivAt (fun s => acceleration b (y s)) (eventSecond b (y t)) t := by
  have d := hasDerivAt_pi.mp ((h t ht.le).hasDerivAt (Ici_mem_nhds ht))
  have k := (((d 1).const_mul kk).add (d 2)).add ((d 3).const_mul mm)
  have v0 : HasDerivAt (fun s => rhs b (y s) 0) (fieldRate b (y t) 0) t :=
    (d 0).fun_mul (((d 0).const_sub 1).sub k)
  have v1 := h.eventRate ht
  have v2 : HasDerivAt (fun s => rhs b (y s) 2) (fieldRate b (y t) 2) t :=
    ((d 1).sub (d 2)).const_mul ee
  have v3 : HasDerivAt (fun s => rhs b (y s) 3) (fieldRate b (y t) 3) t :=
    (((d 1).sub (d 3)).add_const (shiftQ b)).const_mul ff
  apply ((((((d 3).fun_mul v0).add ((d 0).fun_mul v3)).const_mul gg).sub
    (((d 2).const_add dd).fun_mul v1)).sub ((d 1).fun_mul v2)).congr_deriv
  unfold eventSecond
  simp only [event,show fieldRate b (y t) 1 = acceleration b (y t) from rfl]
  ring

theorem isolate_by_polynomial {x : Arg} {T L : ℝ} (h : Ahead x.1 (evolve x))
    (ht : 1 ≤ T) (lp : 0 ≤ L)
    (margin : acceleration x.1 (evolve x T) + 0.00199*L < 0)
    (bound : ∀ s ∈ Ioo (T-0.00199) T, -L ≤ eventSecond x.1 (evolve x s)) :
    IsolatedHit x T := by
  refine ⟨L,lp,margin,fun s m => ⟨_,h.second ?_,bound s m⟩⟩
  linarith only [ht,m.1]

theorem Ahead.bracket (h : Ahead b y) {c r m : ℝ} (pos : 0 < c-r)
    (rp : 0 < r) (err : |event b (y c)| < r*m)
    (slope : ∀ s ∈ Ioo (c-r) (c+r), acceleration b (y s) ≤ -m) :
    0 ≤ event b (y (c-r)) ∧ event b (y (c+r)) ≤ 0 := by
  let f := fun s => event b (y s)
  let g := fun s => acceleration b (y s)
  have aux {u v : ℝ} (lo : c-r ≤ u) (hi : v ≤ c+r) (lt : u < v) :
      f v - f u ≤ -m * (v-u) := by
    have d (s : ℝ) (hs : u ≤ s) : HasDerivAt f (g s) s :=
      h.eventRate (pos.trans_le (lo.trans hs))
    have cont : ContinuousOn f (Icc u v) :=
      fun s hs => (d s hs.1).continuousAt.continuousWithinAt
    obtain ⟨s,hs,eq⟩ := exists_hasDerivAt_eq_slope f g lt cont (fun s hs => d s hs.1.le)
    have z := slope s ⟨lo.trans_lt hs.1,hs.2.trans_le hi⟩
    change g s ≤ -m at z
    rwa [eq,div_le_iff₀ (sub_pos.mpr lt)] at z
  have l := aux le_rfl (show c ≤ c+r by linarith) (by linarith)
  have u := aux (show c-r ≤ c by linarith) le_rfl (by linarith)
  change |f c| < r*m at err
  change 0 ≤ f (c-r) ∧ f (c+r) ≤ 0
  constructor <;> linarith only [l,u,(abs_lt.mp err).1,(abs_lt.mp err).2]

structure PeakTest (a : Band) (R : TimeBox) : Prop where
  closed : IsClosed R.box
  convex : Convex ℝ R.box
  model : ContinuousOn R.center (R.panel.domain a)
  radius : ∀ x ∈ R.panel.domain a, R.err x ∈ Icc (0:ℝ) 0.00046 ∧
    R.center x - R.err x ≥ 1 ∧ R.center x + R.err x ≤ 40
  correction : ∀ x ∈ R.panel.domain a, ∃ m : ℝ, 0 < R.err x ∧
    |event x.1 (evolve x (R.center x))| < R.err x*m ∧
    ∀ s ∈ Ioo (R.center x - R.err x) (R.center x + R.err x),
      acceleration x.1 (evolve x s) ≤ -m
  read : ∀ x ∈ R.panel.domain a, ∀ T, R.hit x T →
    0 < peakA x.1 (evolve x T) ∧ 0 < evolve x T 3 ∧
    ImageCheck a.window x.2 (coords x.1 (evolve x T)) ∧ (∃ L : ℝ, 0 ≤ L ∧
      acceleration x.1 (evolve x T) + 0.00199*L < 0 ∧
      ∀ s ∈ Ioo (T-0.00199) T, -L ≤ eventSecond x.1 (evolve x s))
  jacobian : ∀ b ∈ Ico (0.87899:ℝ) 1, ∃ D : Section → Section →L[ℝ] Section,
    (∀ p ∈ R.panel.slice a b, HasFDerivWithinAt (fun z => R.panel.out (b,z)) (D p)
      (R.panel.slice a b) p) ∧ (∀ p ∈ R.panel.slice a b, a.rows (D p))

theorem PeakTest.sound {a : Band} {R : TimeBox} (p : PeakTest a R)
    (ha : a ∈ bands) : BoxTest a R := by
  refine ⟨p.closed,p.convex,p.model,p.radius,?_,?_,p.jacobian⟩
  · intro x hx
    obtain ⟨m,r,err,d⟩ := p.correction x hx
    exact (evolve_spec ha hx).2.bracket (zero_lt_one.trans_le (p.radius x hx).2.1) r err d
  intro x hx T hit
  obtain ⟨u,v,w,L,l,e,d⟩ := p.read x hx T hit
  exact ⟨u,v,w,isolate_by_polynomial (evolve_spec ha hx).2
    ((p.radius x hx).2.1.trans hit.1.1) l e d⟩

theorem global_from_peak_tests
    (central : ∀ a ∈ bands, ∃ n : ℕ, ∃ R : Fin n → TimeBox,
      (∀ b ∈ Ico (0.87899:ℝ) 1, a.contains b → ∀ p ∈ a.window.core,
        ∃ i, (b,p) ∈ (R i).box) ∧ (∀ i, PeakTest a (R i)) ∧
      ∀ i j, ((R i).panel.domain a ∩ (R j).panel.domain a).Nonempty →
        ∃ x ∈ (R i).panel.domain a ∩ (R j).panel.domain a,
          |(R i).center x - (R j).center x| + (R i).err x + (R j).err x < 0.00191)
    (progress : ∀ a ∈ bands, ∀ b ∈ Ico (0.87899:ℝ) 1, a.contains b → ProgressChecks b a.window)
    (entrance : ∀ b ∈ Ico (0.87899:ℝ) 1, EntranceChecks b)
    {b : ℝ} (hb : b ∈ Ico (0.87899:ℝ) 1) : CycleConclusion (nw b) (eq4 b) := by
  apply WideChecks.returns _ hb
  refine ⟨?_,progress,entrance⟩
  intro a ha
  obtain ⟨n,R,c,p,j⟩ := central a ha
  exact ⟨n,R,c,fun i => (p i).sound ha,j⟩
end
end AGlob.Entry
#print axioms AGlob.Entry.PeakTest.sound
#print axioms AGlob.Entry.global_from_peak_tests
