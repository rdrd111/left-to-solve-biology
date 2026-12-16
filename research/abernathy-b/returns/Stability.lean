import Crossing
namespace AGlob.Entry
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- Data to be established by the central return computation (group 0).
    The contraction is measured with one distance on the whole window.
    No Lyapunov stability or periodic orbit is assumed. -/
structure Central (b : ℝ) (W : Window) (P : Section → Section)
    (d : Section → Section → ℝ) : Prop where
  positive : 0 < W.lo
  ne : W.core.Nonempty
  inside : ∀ p ∈ W.core, P p ∈ interior W.core
  initial : ∀ p ∈ W.core, ∀ i, 0 < embedPeak b p i
  segment : ∀ p ∈ W.core, Leg b p (P p)
  slope : ∀ p ∈ W.core, acceleration b (embedPeak b (P p)) < 0
  gap : ContinuousOn (fun p => d p (P p)) W.core
  shrink : ∀ p ∈ W.core, ∀ q ∈ W.core, p ≠ q → d (P p) (P q) < d p q

variable {b : ℝ} {W : Window} {P : Section → Section} {d : Section → Section → ℝ}

theorem Window.compact (W : Window) : IsCompact W.core :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

theorem Central.maps (a : Central b W P d) : MapsTo P W.core W.core :=
  fun _ hp => interior_subset (a.inside _ hp)

theorem Central.fixed (a : Central b W P d) :
    ∃ p ∈ W.core, P p = p ∧ ∀ q ∈ W.core, P q = q → q = p :=
  compact_fixed Subset.rfl W.compact a.ne a.maps a.gap a.shrink

theorem Central.embed_cont (a : Central b W P d) : ContinuousOn (embedPeak b) W.core := by
  intro p hp
  apply ContinuousAt.continuousWithinAt
  have pos := a.positive.trans_le hp.1.1
  have den : p.1 + 2 ≠ 0 := by positivity
  have cs : ContinuousAt (fun q : Section => profileS b q.1) p := by
    unfold profileS; dsimp only; fun_prop (disch := assumption)
  have cj : ContinuousAt (fun q : Section => profileJ b q.1) p := by
    unfold profileJ; dsimp only; fun_prop (disch := assumption)
  have dw : gg*(vR b + p.1*(1 - (p.2.2+profileJ b p.1)*(vR b+p.1))) ≠ 0 :=
    (mul_pos gg_pos (a.initial p hp 3)).ne'
  apply continuousAt_pi.mpr
  intro i
  fin_cases i <;> simp [embedPeak,peakState] <;> fun_prop (disch := assumption)

/-- Stability modulo phase of the continuous trajectory from the bounded
    return legs. The selected times need not be continuous here. -/
theorem Central.stable (a : Central b W P d) (hb : 0.87899 ≤ b) (hu : b < 1)
    {g : ℝ → Pt} (dg : orbit b g) {p : Section} (hp : p ∈ W.core)
    (fixed : P p = p) (start : g 0 = embedPeak b p)
    {T : ℝ} (ht : 0 < T) (hit : g T = g 0) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, Ahead b x → dist (x 0) (g 0) < δ →
       ∀ t : ℝ, 0 ≤ t → ∃ s : ℝ, dist (x t) (g s) < ε := by
  have inter : W.core ∈ 𝓝 p := mem_interior_iff_mem_nhds.mp (fixed ▸ a.inside p hp)
  obtain ⟨ρ,pr,track⟩ := (dg.ahead.walk 40).shadow he
  have near : embedPeak b ⁻¹' Metric.ball (g 0) ρ ∈ 𝓝 p :=
    ((a.embed_cont p hp).continuousAt inter).preimage_mem_nhds (by
      rw [start]; exact Metric.ball_mem_nhds _ pr)
  obtain ⟨U,pu,sub,small,inv⟩ := sublevel_trap W.compact a.maps a.gap a.shrink inter fixed near
  have legs (q : Section) (hq : q ∈ U) := a.segment q (sub hq)
  have shadow (x : ℝ → Pt) (dx : Walk b x 40) (q : Section) (hq : q ∈ U)
      (e : x 0 = embedPeak b q) :
      ∀ t ∈ Icc (0:ℝ) 40, dist (x t) (g t) < ε :=
    track x dx (by rw [e]; exact Metric.mem_ball.mp (small hq))
  have neg := a.slope p hp
  rw [fixed] at neg
  obtain ⟨δ,pδ,enter⟩ := capture hb hu (a.positive.trans_le hp.1.1)
    (a.initial p hp 3) dg ht (hit.trans start) neg pu he
  refine ⟨δ,pδ,?_⟩
  intro x dx close t pt
  obtain ⟨v,pv,first,q,hq,arr⟩ := enter x dx close
  rcases le_total t v with lt|gt
  · exact ⟨t,first t ⟨pt,lt⟩⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (t-v)
  have hit' : x (v+0) = embedPeak b q := by simpa using arr
  simpa only [add_sub_cancel] using track_legs inv legs shadow n (dx.shift pv.le) hq hit'
    (show t-v ∈ Icc (0:ℝ) n from ⟨sub_nonneg.mpr gt,hn.le⟩)
end
end AGlob.Entry
#print axioms AGlob.Entry.Central.stable
