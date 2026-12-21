import Boundary
namespace AGlob.Entry
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

open Bio.oncolytic_virotherapy_abernathy_conjecture

variable {b : ℝ} {W : Window} {P : Section → Section} {d : Section → Section → ℝ}

/-- The fixed point yields a periodic solution without presupposing a
    trajectory that fails to converge to the equilibrium. -/
theorem Central.cycle (a : Central b W P d) (hb : 0.87899 ≤ b) (hu : b < 1) :
    ∃ T ∈ Icc (1:ℝ) 40, ∃ g : ℝ → State,
      PeriodicData (nw b) T g ∧ (∀ t, InPosOrthant (g t)) ∧ StableAt (nw b) g T := by
  have bp : 0 < b := by linarith
  obtain ⟨p,hp,fixed,_⟩ := a.fixed
  obtain ⟨T,ht,f,df,init,arr⟩ := a.segment p hp
  rw [fixed,← init] at arr
  have pt := zero_lt_one.trans_le ht.1
  obtain ⟨z,dz,start,per⟩ := df.repeat_loop pt arr
  have z0 := start.trans init
  have zp := dz.positive_periodic bp hu (fun i => by rw [z0]; exact a.initial p hp i) pt per
  let g (t : ℝ) := restore (z t)
  have dg := restore_orbit bp hu dz
  have pos (t : ℝ) : InPosOrthant (g t) := fun i => mul_pos (factor_pos i) (zp t i)
  have period (t : ℝ) : g (t+T) = g t := congrArg restore (per t)
  have sol : IsSolution (nw b) g :=
    ⟨fun t _ i => (pos t i).le,fun t _ => (dg t).hasDerivWithinAt⟩
  have anchor : state b (normX b (g 0)) = embedPeak b p := by
    rw [← encode_eq bp hu,show g 0 = restore (z 0) from rfl,encode_restore,z0]
  have varies : ∃ t, g t ≠ g 0 := by
    by_contra! constant
    have cp : (fun t => event b (z t)) = (fun _ => event b (z 0)) := by
      funext t
      have h := congrArg encode (constant t)
      simp only [g,encode_restore] at h
      rw [h]
    have stat := event_deriv dz 0
    rw [cp] at stat
    have no := stat.unique (hasDerivAt_const _ _)
    have neg := a.slope p hp
    rw [fixed,← z0,no] at neg
    exact lt_irrefl _ neg
  exact ⟨T,ht,g,periodic_data sol pt period varies,pos,
    a.original_stable hb hu hp fixed pt period dg anchor⟩

/-- Finite return conditions off the central region. The core itself
    is handled by Central. -/
structure Outer (b : ℝ) (W : Window) : Prop where
  below : ∀ p ∈ W.outer, p.1 < W.lo →
    ∃ q ∈ W.outer, returns b p q ∧ (1+0.00000005)*p.1 ≤ q.1 ∧ q.1 ≤ W.hi
  above : ∀ p ∈ W.outer, W.hi < p.1 →
    ∃ q ∈ W.outer, returns b p q ∧ q.1 ≤ (1-0.00000005)*p.1 ∧ W.lo ≤ q.1
  middle : ∀ p, intermediate b p → p ∈ W.outer ∨ ∃ q ∈ W.outer, returns b p q

theorem Central.combine (a : Central b W P d) (o : Outer b W) :
    ReturnTests b W P d :=
  ⟨a.positive,a.embed_cont,a.maps,fun p h => (a.segment p h).returns,a.gap,
    a.shrink,o.below,o.above,o.middle⟩

/-- The parameterized dynamical conclusion in the original coordinates.
    The period need not be the least period. -/
def CycleConclusion (N : ℝ) (eq : State) : Prop :=
  ∃ T ∈ Icc (1:ℝ) 40, ∃ g : ℝ → State,
    PeriodicData N T g ∧ (∀ t, InPosOrthant (g t)) ∧ StableAt N g T ∧
    (∀ y : ℝ → State, ∀ S : ℝ, IsSolution N y → 0 < S →
      (∀ t, y (t+S) = y t) → (∃ t, y t ≠ y 0) → ∃ τ : ℝ, ∀ t, y t = g (t+τ)) ∧
    (∀ y : ℝ → State, IsSolution N y → 0 < U (y 0) →
      (¬ Tendsto y atTop (𝓝 eq)) → Approaches y g T ∧ omega4 y = g '' Icc 0 T)

/-- Conditional on the entry, intermediate, progress and central
    computations, with no stability or existence witness premise. -/
theorem from_returns (hb : 0.87899 ≤ b) (hu : b < 1)
    (a : Central b W P d) (o : Outer b W) (entry : EntryTests b) :
    CycleConclusion (nw b) (eq4 b) := by
  obtain ⟨T,ht,g,data,pos,stable⟩ := a.cycle hb hu
  have check := a.combine o
  refine ⟨T,ht,g,data,pos,stable,?_,?_⟩
  · intro y S h py per var
    exact periodic_unique hb hu entry check (periodic_data h py per var) data
  intro y sol uy nt
  obtain ⟨_,_,_,_,S,ps,f,_,sf,per,nz,hf⟩ := cycle_in_limit hb hu sol uy nt entry check
  have varies : ∃ t, f t ≠ f 0 := by
    by_contra! cc
    have h := (hf 0).2.2
    exact nz (h.unique ((hasDerivAt_const (0:ℝ) (f 0)).congr_of_eventuallyEq
      (Eventually.of_forall cc)))
  obtain ⟨τ,shift⟩ := periodic_unique hb hu entry check data (periodic_data sf ps per varies)
  have inc (t : ℝ) : g t ∈ omega4 y := by rw [shift]; exact (hf _).2.1
  have near := attraction_of_anchor sol stable (inc 0)
  have cg : Continuous g := continuous_iff_continuousAt.mpr (fun t => (data.deriv t).continuousAt)
  refine ⟨near,Subset.antisymm (omega_subset_of_approaches cg near) ?_⟩
  rintro _ ⟨t,_,rfl⟩
  exact inc t
end
end AGlob.Entry
#print axioms AGlob.Entry.Central.cycle
#print axioms AGlob.Entry.from_returns
