import Times
namespace AGlob.Entry
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- The image checks allow an inward displacement instead of direct
    comparison with either amplitude boundary. -/
def ImageCheck (W : Window) (p q : Section) : Prop :=
  (W.lo < q.1 ∨ 0 < q.1 - p.1) ∧ (q.1 < W.hi ∨ q.1 - p.1 < 0) ∧
  |q.2.1| < W.ds ∧ |q.2.2| < W.dt

theorem ImageCheck.inside {W : Window} {p q : Section} (h : ImageCheck W p q)
    (m : p ∈ W.core) : q ∈ interior W.core := by
  obtain ⟨lo,hi,s,j⟩ := h
  simp only [Window.core,interior_prod_eq,interior_Icc]
  refine ⟨⟨?_,?_⟩,abs_lt.mp s,abs_lt.mp j⟩
  · exact lo.elim id fun e => m.1.1.trans_lt (sub_pos.mp e)
  · exact hi.elim id fun e => (sub_neg.mp e).trans_le m.1.2

theorem Window.convex (W : Window) : Convex ℝ W.core :=
  (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))

/-- The parameter b varies as well as the three section coordinates.
    Derivatives are only required in the latter coordinates. -/
abbrev Arg := ℝ × Section

structure Panel where
  box : Set Arg
  time : Arg → ℝ
  out : Arg → Section

def Panel.domain (R : Panel) (a : Band) : Set Arg :=
  (Ico (0.87899:ℝ) 1 ×ˢ a.window.core) ∩ R.box

def Panel.slice (R : Panel) (a : Band) (b : ℝ) : Set Section :=
  {p | (b,p) ∈ R.domain a}

structure PanelTest (a : Band) (R : Panel) : Prop where
  closed : IsClosed R.box
  convex : Convex ℝ R.box
  cont : TimeModel (R.domain a) R.time
  image : ∀ x ∈ R.domain a, ImageCheck a.window x.2 (R.out x)
  flight : ∀ x ∈ R.domain a, Timed x.1 x.2 (R.out x) (R.time x)
  deriv : ∀ b ∈ Ico (0.87899:ℝ) 1, ∃ D : Section → Section →L[ℝ] Section,
    (∀ p ∈ R.slice a b, HasFDerivWithinAt (fun z => R.out (b,z)) (D p) (R.slice a b) p) ∧
    (∀ p ∈ R.slice a b, a.rows (D p))

variable {a : Band} {R S : Panel} {b : ℝ}

theorem PanelTest.convex_domain (h : PanelTest a R) : Convex ℝ (R.domain a) :=
  ((convex_Ico _ _).prod a.window.convex).inter h.convex

theorem PanelTest.closed_slice (h : PanelTest a R) (hb : b ∈ Ico (0.87899:ℝ) 1) :
    IsClosed (R.slice a b) := by
  have e : R.slice a b = a.window.core ∩ (fun p => (b,p)) ⁻¹' R.box := by
    ext p
    exact ⟨fun m => ⟨m.1.2,m.2⟩,fun m => ⟨⟨hb,m.1⟩,m.2⟩⟩
  rw [e]
  exact a.window.compact.isClosed.inter (h.closed.preimage (by fun_prop))

theorem PanelTest.convex_slice (h : PanelTest a R) (b : ℝ) : Convex ℝ (R.slice a b) := by
  intro p hp q hq u v hu hv eq
  have m := h.convex_domain (show (b,p) ∈ R.domain a from hp)
    (show (b,q) ∈ R.domain a from hq) hu hv eq
  change (u • b + v • b, u • p + v • q) ∈ R.domain a at m
  rw [← add_smul,eq,one_smul] at m
  exact m

theorem PanelTest.out_domain (h : PanelTest a R) (ha : a ∈ bands) {x : Arg}
    (m : x ∈ R.domain a) : peakDomain (R.out x) :=
  Band.domain ha (Band.subset ha (interior_subset ((h.image _ m).inside m.1.2)))

/-- The comparison is made once per nonempty overlap, before fixing b. -/
def Corner (a : Band) (R S : Panel) : Prop :=
  (R.domain a ∩ S.domain a).Nonempty →
    ∃ x ∈ R.domain a ∩ S.domain a, |R.time x - S.time x| < 0.00191

theorem PanelTest.agree (h : PanelTest a R) (k : PanelTest a S) (ha : a ∈ bands)
    (c : Corner a R S) : EqOn R.out S.out (R.domain a ∩ S.domain a) := by
  intro y hy
  have same (x : Arg) (hx : x ∈ R.domain a ∩ S.domain a)
      (cl : |R.time x - S.time x| < 0.00199) : R.time x = S.time x ∧ R.out x = S.out x :=
    Timed.same hx.1.1.1.1 hx.1.1.1.2 (h.flight x hx.1) (k.flight x hx.2)
      (h.out_domain ha hx.1) (k.out_domain ha hx.2) cl
  have e := match_models (h.convex_domain.inter k.convex_domain).isPreconnected
    (h.cont.mono inter_subset_left) (k.cont.mono inter_subset_right)
    (fun x hx near => (same x hx near).1) (c ⟨y,hy⟩) hy
  exact (same y hy (by rw [e]; norm_num)).2

structure PanelChecks (a : Band) {n : ℕ} (R : Fin n → Panel) : Prop where
  cover : ∀ b ∈ Ico (0.87899:ℝ) 1, a.contains b → ∀ p ∈ a.window.core,
    ∃ i, (b,p) ∈ (R i).box
  test : ∀ i, PanelTest a (R i)
  glue : ∀ i j, Corner a (R i) (R j)

variable {n : ℕ} {panels : Fin n → Panel}

theorem PanelChecks.assemble (h : PanelChecks a panels) (ha : a ∈ bands)
    (hb : b ∈ Ico (0.87899:ℝ) 1) (m : a.contains b) :
    ∃ P : Section → Section, Central b a.window P a.gauge := by
  have select (p : Section) : ∃ q, ∀ i, p ∈ (panels i).slice a b → q = (panels i).out (b,p) := by
    by_cases ok : ∃ i, p ∈ (panels i).slice a b
    · obtain ⟨i,hi⟩ := ok
      exact ⟨(panels i).out (b,p),fun j hj => (h.test i).agree (h.test j) ha (h.glue i j) ⟨hi,hj⟩⟩
    exact ⟨p,fun i hi => (ok ⟨i,hi⟩).elim⟩
  obtain ⟨P,agree⟩ := Classical.axiomOfChoice select
  have cover (p : Section) (hp : p ∈ a.window.core) : ∃ i, p ∈ (panels i).slice a b := by
    obtain ⟨i,hi⟩ := h.cover b hb m p hp
    exact ⟨i,⟨hb,hp⟩,hi⟩
  have bounds : PieceBounds a a.window.core P (fun i => (panels i).slice a b) := by
    refine ⟨cover,fun i => (h.test i).closed_slice hb,fun i => (h.test i).convex_slice b,?_⟩
    intro i
    obtain ⟨D,d,t⟩ := (h.test i).deriv b hb
    exact ⟨D,fun p hp => (d p hp).congr (fun {x} hx => agree x i hx) (agree p i hp),t⟩
  have inside (p : Section) (hp : p ∈ a.window.core) : P p ∈ interior a.window.core := by
    obtain ⟨i,hi⟩ := cover p hp
    rw [agree p i hi]
    exact ((h.test i).image (b,p) hi).inside hp
  refine ⟨P,(Band.bounds ha).1,Band.nonempty ha,inside,?_,?_,?_,bounds.gap,
    bounds.shrink a.window.convex⟩
  · exact fun p hp => (band_sign hb.1 hb.2 ha (Band.subset ha hp)).1
  · intro p hp
    obtain ⟨i,hi⟩ := cover p hp
    rw [agree p i hi]
    exact ((h.test i).flight (b,p) hi).leg
  · exact fun p hp => (band_sign hb.1 hb.2 ha
      (Band.subset ha (interior_subset (inside p hp)))).2.2
end
end AGlob.Entry
#print axioms AGlob.Entry.PanelTest.agree
#print axioms AGlob.Entry.PanelChecks.assemble
