import Correction
namespace AGlob.Entry
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- The five possible rows in the entry computation. A row is chosen
    by an upper bound, so it need not give a lower amplitude bound. -/
def RowTest (b : ℝ) (p : Section) : Prop :=
  0 < p.1 ∧ (
  (p.1 < 2.2 ∧ 0.87899 ≤ b ∧ |p.2.1| < 0.020 ∧ |p.2.2| < 0.007) ∨
  (p.1 < 3.4 ∧ 0.904 ≤ b ∧ |p.2.1| < 0.018 ∧ |p.2.2| < 0.005) ∨
  (p.1 < 4.6 ∧ 0.946 ≤ b ∧ |p.2.1| < 0.012 ∧ |p.2.2| < 0.003) ∨
  (p.1 < 5.75 ∧ 0.980 ≤ b ∧ |p.2.1| < 0.007 ∧ |p.2.2| < 0.0015) ∨
  (p.1 < 7.25 ∧ 0.995 ≤ b ∧ |p.2.1| < 0.0025 ∧ |p.2.2| < 0.0008))

theorem RowTest.inter {b : ℝ} {p : Section} (h : RowTest b p) : intermediate b p := by
  obtain ⟨pos,row⟩ := h
  have limits : (p.1 < 2.2 → 0.87899 ≤ b ∧ |p.2.1| ≤ 0.020 ∧ |p.2.2| ≤ 0.007) ∧
      (2.2 ≤ p.1 → 0.904 ≤ b ∧ |p.2.1| ≤ 0.018 ∧ |p.2.2| ≤ 0.005) ∧
      (3.4 ≤ p.1 → 0.946 ≤ b ∧ |p.2.1| ≤ 0.012 ∧ |p.2.2| ≤ 0.003) ∧
      (4.6 ≤ p.1 → 0.980 ≤ b ∧ |p.2.1| ≤ 0.007 ∧ |p.2.2| ≤ 0.0015) ∧
      (5.75 ≤ p.1 → 0.995 ≤ b ∧ |p.2.1| ≤ 0.0025 ∧ |p.2.2| ≤ 0.0008) ∧
      p.1 ≤ 7.25 := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    all_goals
      rcases row with ⟨u,v,s,t⟩|⟨u,v,s,t⟩|⟨u,v,s,t⟩|⟨u,v,s,t⟩|⟨u,v,s,t⟩
      all_goals first | (intro k; exact ⟨by linarith,by linarith,by linarith⟩) | linarith
  obtain ⟨l1,l2,l3,l4,l5,top⟩ := limits
  rcases lt_or_ge p.1 2.2 with m|m
  · exact Or.inl ⟨⟨pos,m.le⟩,l1 m⟩
  right
  rcases lt_or_ge p.1 3.4 with n|n
  · exact Or.inl ⟨⟨m,n.le⟩,l2 m⟩
  right
  rcases lt_or_ge p.1 4.6 with u|u
  · exact Or.inl ⟨⟨n,u.le⟩,l3 n⟩
  right
  rcases lt_or_ge p.1 5.75 with v|v
  · exact Or.inl ⟨⟨u,v.le⟩,l4 u⟩
  exact Or.inr ⟨⟨v,top⟩,l5 v⟩

/-- Sufficient conditions on the two entry charts, groups 3 and 4. -/
def EntranceChecks (b : ℝ) : Prop :=
  ∀ m a, Kept m a → ∀ r s t, a.contains b r s t → Range m b r →
    Landing b (decode m b r (input m b r s t)) (RowTest b)

theorem EntranceChecks.sound {b : ℝ} (h : EntranceChecks b) : EntryTests b := by
  intro m a kept r s t mem hg z init dz
  have dy : orbit b (fun v => decode m b r (z v)) := fun v => decoded_deriv hg (dz v)
  obtain ⟨T,ht,q,test,eq⟩ := (h m a kept r s t mem hg).hit hg.lower hg.upper dy
    (congrArg (decode m b r) init)
  exact ⟨T,ht.1,q,test.inter,eq⟩

def UpGoal (w : Window) (p q : Section) : Prop :=
  q ∈ w.outer ∧ 1.0000001 < q.1 / p.1 ∧ q.1 < w.hi

def DownGoal (w : Window) (p q : Section) : Prop :=
  q ∈ w.outer ∧ q.1 / p.1 < 0.9999999 ∧ w.lo < q.1

/-- Groups 1 and 2. Intermediate states already in the outer box do
    not require another integration. -/
structure ProgressChecks (b : ℝ) (w : Window) : Prop where
  lower : ∀ p ∈ w.outer, p.1 < w.lo → Landing b (embedPeak b p) (UpGoal w p)
  upper : ∀ p ∈ w.outer, w.hi < p.1 → Landing b (embedPeak b p) (DownGoal w p)
  middle : ∀ p, intermediate b p → p ∉ w.outer → Landing b (embedPeak b p) (· ∈ w.outer)

variable {a : Band} {b : ℝ}

theorem Band.midpoint (ha : a ∈ bands) :
    ∃ q ∈ a.window.outer, 1.0000001 * a.window.lo < q.1 ∧
      q.1 < 0.9999999 * a.window.hi ∧ a.window.lo < q.1 ∧ q.1 < a.window.hi := by
  obtain ⟨u,v,w,r,_,t,_⟩ := Band.bounds ha
  have apart : a.window.lo + 0.00001 ≤ a.window.hi := by
    have e : a.low + 1 ≤ a.high := (covers_valid grid.1 a ha).2.2.1
    have er : (a.low:ℝ) + 1 ≤ a.high := by exact_mod_cast e
    simp only [Band.window]
    linarith
  let m := (a.window.lo + a.window.hi)/2
  have ml : a.window.lo < m := by unfold m; linarith
  have mh : m < a.window.hi := by unfold m; linarith
  refine ⟨(m,0,0),Band.subset ha ⟨⟨ml.le,mh.le⟩,⟨neg_nonpos.mpr r.le,r.le⟩,
    ⟨neg_nonpos.mpr t.le,t.le⟩⟩,?_,?_,ml,mh⟩
  · change 1.0000001 * a.window.lo < m
    unfold m; linarith
  · change m < 0.9999999 * a.window.hi
    unfold m; linarith

theorem ProgressChecks.sound (ha : a ∈ bands) (hb : 0.87899 ≤ b) (hu : b < 1)
    (test : ProgressChecks b a.window) : Outer b a.window := by
  obtain ⟨m,box,lo,hi,ml,mh⟩ := Band.midpoint ha
  constructor
  · intro p hp small
    have ex : UpGoal a.window p m :=
      ⟨box,(lt_div_iff₀ hp.1.1).mpr (by linarith only [small,lo]),mh⟩
    obtain ⟨q,⟨out,ratio,cap⟩,ret⟩ := (test.lower p hp small).to_return hb hu ⟨m,ex⟩
    exact ⟨q,out,ret,by linarith only [(lt_div_iff₀ hp.1.1).mp ratio,hp.1.1],cap.le⟩
  · intro p hp large
    have ex : DownGoal a.window p m :=
      ⟨box,(div_lt_iff₀ hp.1.1).mpr (by linarith only [large,hi]),ml⟩
    obtain ⟨q,⟨out,ratio,cap⟩,ret⟩ := (test.upper p hp large).to_return hb hu ⟨m,ex⟩
    exact ⟨q,out,ret,by linarith only [(div_lt_iff₀ hp.1.1).mp ratio,hp.1.1],cap.le⟩
  · intro p entry
    by_cases already : p ∈ a.window.outer
    · exact Or.inl already
    exact Or.inr ((test.middle p entry already).to_return hb hu ⟨m,box⟩)
end
end AGlob.Entry
#print axioms AGlob.Entry.EntranceChecks.sound
#print axioms AGlob.Entry.ProgressChecks.sound
