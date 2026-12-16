import Spectrum
namespace AGlob.Entry
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- The central data contain a time enclosure, not a purported solution
    segment. The input state and its evolution are fixed by the equations. -/
structure TimeBox where
  box : Set Arg
  center : Arg → ℝ
  err : Arg → ℝ

def evolve (x : Arg) := motion x.1 (embedPeak x.1 x.2)
def TimeBox.times (R : TimeBox) (x : Arg) :=
  Icc (R.center x - R.err x) (R.center x + R.err x)
def TimeBox.hit (R : TimeBox) (x : Arg) (t : ℝ) :=
  t ∈ R.times x ∧ event x.1 (evolve x t) = 0

def TimeBox.pick (R : TimeBox) (x : Arg) : ℝ := by
  classical
  exact if h : ∃ t, R.hit x t then Classical.choose h else 0

def TimeBox.panel (R : TimeBox) : Panel :=
  ⟨R.box,R.pick,fun x => coords x.1 (evolve x (R.pick x))⟩

/-- A lower bound on the derivative of the acceleration is sufficient
    on the short interval preceding the event. -/
def IsolatedHit (x : Arg) (T : ℝ) : Prop :=
  let f := fun t => acceleration x.1 (evolve x t)
  ∃ L : ℝ, 0 ≤ L ∧ f T + 0.00199*L < 0 ∧
    ∀ t ∈ Ioo (T-0.00199) T, ∃ d : ℝ, HasDerivAt f d t ∧ -L ≤ d

structure BoxTest (a : Band) (R : TimeBox) : Prop where
  closed : IsClosed R.box
  convex : Convex ℝ R.box
  model : ContinuousOn R.center (R.panel.domain a)
  radius : ∀ x ∈ R.panel.domain a, R.err x ∈ Icc (0:ℝ) 0.00046 ∧
    R.center x - R.err x ≥ 1 ∧ R.center x + R.err x ≤ 40
  signs : ∀ x ∈ R.panel.domain a,
    0 ≤ event x.1 (evolve x (R.center x - R.err x)) ∧
    event x.1 (evolve x (R.center x + R.err x)) ≤ 0
  read : ∀ x ∈ R.panel.domain a, ∀ T, R.hit x T →
    0 < peakA x.1 (evolve x T) ∧ 0 < evolve x T 3 ∧
    ImageCheck a.window x.2 (coords x.1 (evolve x T)) ∧ IsolatedHit x T
  jacobian : ∀ b ∈ Ico (0.87899:ℝ) 1, ∃ D : Section → Section →L[ℝ] Section,
    (∀ p ∈ R.panel.slice a b, HasFDerivWithinAt (fun z => R.panel.out (b,z)) (D p)
      (R.panel.slice a b) p) ∧ (∀ p ∈ R.panel.slice a b, a.rows (D p))

variable {a : Band} {R S : TimeBox} {x : Arg}

theorem evolve_spec (ha : a ∈ bands) (m : x ∈ R.panel.domain a) :
    evolve x 0 = embedPeak x.1 x.2 ∧ Ahead x.1 (evolve x) := by
  have hb := m.1.1.1
  have hu := m.1.1.2
  have pos := (band_sign hb hu ha (Band.subset ha m.1.2)).1
  have h := motion_spec (show 0 < x.1 by linarith) hu (fun i => (pos i).le)
  exact ⟨h.1,h.2.1⟩

theorem BoxTest.found (h : BoxTest a R) (ha : a ∈ bands) (m : x ∈ R.panel.domain a) :
    R.hit x (R.pick x) := by
  obtain ⟨rad,lo,hi⟩ := h.radius x m
  have sub : R.times x ⊆ Icc (0:ℝ) 40 := Icc_subset_Icc (zero_le_one.trans lo) hi
  have walk := (evolve_spec ha m).2.walk 40
  have cont := (event_cont x.1).comp_continuousOn (walk.cont.mono sub)
  obtain ⟨l,r⟩ := h.signs x m
  have e : ∃ t, R.hit x t := intermediate_value_Icc' (show R.center x - R.err x ≤ R.center x + R.err x by linarith only [rad.1]) cont
    (show (0:ℝ) ∈ Icc (event x.1 (evolve x (R.center x + R.err x)))
      (event x.1 (evolve x (R.center x - R.err x))) from ⟨r,l⟩)
  rw [TimeBox.pick,dif_pos e]
  exact Classical.choose_spec e

theorem BoxTest.approx (h : BoxTest a R) (ha : a ∈ bands) (m : x ∈ R.panel.domain a) :
    |R.center x - R.pick x| ≤ R.err x := by
  obtain ⟨lo,hi⟩ := (h.found ha m).1
  apply abs_le.mpr
  constructor <;> linarith

theorem accel_cont (b : ℝ) : Continuous (acceleration b) := by
  have c : Continuous (rhs b) := field_cont .up b 0
  unfold acceleration
  dsimp only
  fun_prop

theorem BoxTest.sound (h : BoxTest a R) (ha : a ∈ bands) : PanelTest a R.panel := by
  refine ⟨h.closed,h.convex,⟨R.center,h.model,fun x m =>
    (h.approx ha m).trans (h.radius x m).1.2⟩,?_,?_,h.jacobian⟩
  · exact fun x m => (h.read _ m _ (h.found ha m)).2.2.1
  intro x m
  have hit := h.found ha m
  obtain ⟨_,lo,hi⟩ := h.radius x m
  obtain ⟨amp,pos,_,L,lp,margin,der⟩ := h.read x m _ hit
  let T := R.pick x
  have ht : T ∈ Icc (1:ℝ) 40 := ⟨lo.trans hit.1.1,hit.1.2.trans hi⟩
  obtain ⟨start,dy⟩ := evolve_spec ha m
  have w := dy.walk T
  refine ⟨ht,evolve x,w,start,(embed_coords m.1.1.1 m.1.1.2 amp pos hit.2).symm,L,lp,margin,?_⟩
  intro t mt
  change t ∈ Ioo (T-0.00199) T at mt
  have tp : 0 ≤ t := by linarith only [ht.1,mt.1]
  let f := fun t => acceleration x.1 (evolve x t)
  have c : ContinuousOn f (Icc t T) :=
    (accel_cont x.1).comp_continuousOn (w.cont.mono (Icc_subset_Icc_left tp))
  have ok (s : ℝ) (ms : s ∈ Ioo t T) : HasDerivAt f (deriv f s) s ∧ -L ≤ deriv f s := by
    obtain ⟨d,hd,le⟩ := der s ⟨mt.1.trans ms.1,ms.2⟩
    rw [show deriv f s = d from hd.deriv]
    exact ⟨hd,le⟩
  obtain ⟨s,ms,e⟩ := exists_hasDerivAt_eq_slope f (deriv f) mt.2 c (fun s m => (ok s m).1)
  have lim := (ok s ms).2
  rw [e,le_div_iff₀ (sub_pos.mpr mt.2)] at lim
  change f t - f T ≤ (T-t) * L
  linarith only [lim]

/-- Group 0 obligations. Only approximate times at one point per
    nonempty overlap have to be compared. -/
structure BoxChecks (a : Band) {n : ℕ} (R : Fin n → TimeBox) : Prop where
  cover : ∀ b ∈ Ico (0.87899:ℝ) 1, a.contains b → ∀ p ∈ a.window.core,
    ∃ i, (b,p) ∈ (R i).box
  test : ∀ i, BoxTest a (R i)
  corner : ∀ i j, ((R i).panel.domain a ∩ (R j).panel.domain a).Nonempty →
    ∃ x ∈ (R i).panel.domain a ∩ (R j).panel.domain a,
      |(R i).center x - (R j).center x| + (R i).err x + (R j).err x < 0.00191

theorem BoxChecks.sound {n : ℕ} {panels : Fin n → TimeBox} (h : BoxChecks a panels)
    (ha : a ∈ bands) : PanelChecks a (fun i => (panels i).panel) := by
  refine ⟨h.cover,fun i => (h.test i).sound ha,?_⟩
  intro i j m
  obtain ⟨x,hx,c⟩ := h.corner i j m
  obtain ⟨il,ir⟩ := abs_le.mp ((h.test i).approx ha hx.1)
  obtain ⟨jl,jr⟩ := abs_le.mp ((h.test j).approx ha hx.2)
  have e := lt_sub_iff_add_lt.mpr c
  obtain ⟨l,r⟩ := abs_lt.mp (lt_sub_iff_add_lt.mpr e)
  refine ⟨x,hx,?_⟩
  change |(panels i).pick x - (panels j).pick x| < 0.00191
  apply abs_lt.mpr
  constructor <;> linarith only [il,ir,jl,jr,l,r]
end
end AGlob.Entry
#print axioms AGlob.Entry.BoxChecks.sound
