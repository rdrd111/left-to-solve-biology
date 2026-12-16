import Horizon
namespace AGlob.Entry
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- A positive gap that survives mesh refinement certifies a real peak.
    This criterion does not require solving for an event time numerically. -/
theorem peak_between {f : ℝ → ℝ} (cont : Continuous f)
    {l c u floor : ℝ} (lc : l < c) (cu : c < u)
    (left : f l < f c) (right : f u < f c) (above : floor < f c) :
    ∃ v ∈ Ioo l u, IsLocalMax f v ∧ floor < f v ∧ IsMaxOn f (Icc l u) v := by
  obtain ⟨v,hv,mx⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (lc.trans cu).le) cont.continuousOn
  have high : f c ≤ f v := mx (show c ∈ Icc l u from ⟨lc.le,cu.le⟩)
  have lo : l < v := lt_of_le_of_ne hv.1 (by rintro rfl; exact left.not_ge high)
  have hi : v < u := lt_of_le_of_ne hv.2 (by rintro rfl; exact right.not_ge high)
  exact ⟨v,⟨lo,hi⟩,mx.isLocalMax (Icc_mem_nhds lo hi),above.trans_le high,mx⟩

def height (m : Mode) (b r : ℝ) (x : Pt) := decode m b r x 1 - qw b

theorem height_cont (m : Mode) (b r : ℝ) : Continuous (height m b r) := by
  unfold height
  cases m <;> simp [decode] <;> fun_prop

theorem decoded_deriv {m : Mode} {b r t : ℝ} {z : ℝ → Pt}
    (a : Range m b r) (dz : HasDerivAt z (field m b r (z t)) t) :
    HasDerivAt (fun v => decode m b r (z v)) (rhs b (decode m b r (z t))) t := by
  cases m with
  | up => exact dz
  | low =>
    apply hasDerivAt_pi.mpr
    intro i
    rw [rhs_scaled a.pos]
    exact ((hasDerivAt_pi.mp dz i).const_mul (amp b r)).const_add (center b i)

/-- The three shape coordinates at a stationary point above equilibrium. -/
def peakA (b : ℝ) (x : Pt) := x 1 - qw b
def peakS (b : ℝ) (x : Pt) := (x 1-x 2)/peakA b x
def peakJ (b : ℝ) (x : Pt) :=
  (x 1+shiftQ b-x 3)/(peakA b x*(x 1+shiftQ b))

def peakState (b A s j : ℝ) : Pt :=
  let Y := qw b + A
  let Z := qw b + A*(1-s)
  let W := vR b + A*(1-j*(vR b+A))
  ![(dd+Z)*Y/(gg*W),Y,Z,W]

theorem reconstruct {b : ℝ} {x : Pt} (hb : 0.87899 ≤ b) (hu : b < 1)
    (pos : 0 < peakA b x) (wp : 0 < x 3) (stat : rhs b x 1 = 0) :
    peakState b (peakA b x) (peakS b x) (peakJ b x) = x := by
  obtain ⟨_,q,_,h,eq⟩ := param_bounds hb hu
  have y : qw b + peakA b x = x 1 := by unfold peakA; ring
  have l : 0 < x 1+shiftQ b := by linarith only [q.1,h.1,pos,y]
  have z : qw b + peakA b x*(1-peakS b x) = x 2 := by
    unfold peakS
    rw [mul_sub,mul_div_cancel₀ _ pos.ne']
    linarith only [y]
  have w : vR b + peakA b x*(1-peakJ b x*(vR b+peakA b x)) = x 3 := by
    have yl : vR b+peakA b x = x 1+shiftQ b := by linarith only [y,eq]
    unfold peakJ
    rw [yl,mul_sub,mul_one,← mul_assoc,← mul_div_assoc,
        mul_div_mul_left _ _ pos.ne',div_mul_cancel₀ _ l.ne']
    linarith only [yl]
  change gg*x 3*x 0-(dd+x 2)*x 1 = 0 at stat
  have ux : (dd+x 2)*x 1/(gg*x 3) = x 0 :=
    (div_eq_iff (mul_pos gg_pos wp).ne').mpr (by linarith only [stat])
  unfold peakState
  dsimp only
  rw [z,w,y,ux]
  funext i
  fin_cases i <;> rfl

/-- The measured height at the centre must exceed the two boundary
    heights and zero, with a common strictly positive margin. -/
def Bracket (H : ℝ → ℕ → ℝ) (l c u : ℝ) : Prop :=
  0 < l ∧ l < c ∧ c < u ∧ ∃ gap : ℝ, 0 < gap ∧
    ∀ᶠ n in atTop, H l n + gap ≤ H c n ∧ H u n + gap ≤ H c n ∧ gap ≤ H c n

theorem Bracket.exact {H : ℝ → ℕ → ℝ} {f : ℝ → ℝ} {l c u : ℝ}
    (br : Bracket H l c u) (cont : Continuous f)
    (lim : ∀ t, 0 < t → Tendsto (H t) atTop (𝓝 (f t))) :
    ∃ v ∈ Ioo l u, IsLocalMax f v ∧ 0 < f v ∧ IsMaxOn f (Icc l u) v := by
  obtain ⟨hl,lc,cu,g,hg,w⟩ := br
  have hc := hl.trans lc
  have d1 := le_of_tendsto_of_tendsto ((lim l hl).add_const g) (lim c hc)
    (w.mono (fun _ h => h.1))
  have d2 := le_of_tendsto_of_tendsto ((lim u (hc.trans cu)).add_const g) (lim c hc)
    (w.mono (fun _ h => h.2.1))
  have d3 := ge_of_tendsto (lim c hc) (w.mono (fun _ h => h.2.2))
  exact peak_between cont lc cu (by linarith) (by linarith) (hg.trans_le d3)

def sample (m : Mode) (b r : ℝ) (x : Pt) (T : ℝ) (n : ℕ) :=
  height m b r (approximation (field m b r) x T n)

def PeakIn (b : ℝ) (K : Set Pt) (x : Pt) : Prop :=
  x ∈ state b '' K ∧ 0 < peakA b x ∧ rhs b x 1 = 0 ∧
    peakState b (peakA b x) (peakS b x) (peakJ b x) = x

theorem return_from_bracket {m : Mode} {b r l c u : ℝ} {z y : ℝ → Pt}
    (w : Wide b y) (a : Range m b r)
    (dz : ∀ v, HasDerivAt z (field m b r (z v)) v)
    (hz : ∀ v, decode m b r (z v) ∈ state b '' omega4 y)
    (br : Bracket (sample m b r (z 0)) l c u) :
    ∃ v ∈ Ioo l u, IsLocalMax (fun t => height m b r (z t)) v ∧
      PeakIn b (omega4 y) (decode m b r (z v)) := by
  obtain ⟨_,_,_,bounds⟩ := orbit_bounds a w.omega_compact hz
  have cz : Continuous z := continuous_iff_continuousAt.mpr (fun t => (dz t).continuousAt)
  obtain ⟨v,hv,mx,above,_⟩ := br.exact ((height_cont m b r).comp cz)
    (fun T ht => (height_cont m b r).continuousAt.tendsto.comp (bounds.convergence dz ht))
  have stat : rhs b (decode m b r (z v)) 1 = 0 :=
    mx.hasDerivAt_eq_zero ((hasDerivAt_pi.mp (decoded_deriv a (dz v)) 1).sub_const (qw b))
  have pos : 0 < peakA b (decode m b r (z v)) := above
  have wp : 0 < decode m b r (z v) 3 := by
    obtain ⟨p,hp,e⟩ := hz v
    rw [← e] at pos ⊢
    change 0 < qw b*p 1-qw b at pos
    change 0 < physW b p
    linarith only [pos,w.W_lower p hp,qw_pos w.hp w.hu.le]
  exact ⟨v,hv,mx,hz v,pos,stat,reconstruct a.lower a.upper pos wp stat⟩
end
end AGlob.Entry
#print axioms AGlob.Entry.return_from_bracket
