import Existence
namespace AGlob.Entry
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

open Bio.oncolytic_virotherapy_abernathy_conjecture

theorem Ahead.unique {b : ℝ} {x y : ℝ → Pt} (dx : Ahead b x) (dy : Ahead b y)
    (init : x 0 = y 0) : EqOn x y (Ici 0) :=
  fun t ht => (dx.walk t).unique (dy.walk t) init (right_mem_Icc.mpr ht)

theorem restore_forward {b : ℝ} (bp : 0 < b) (hu : b < 1)
    {x : ℝ → Pt} (dx : Ahead b x) (pos : ∀ t : ℝ, 0 ≤ t → ∀ i, 0 ≤ x t i) :
    IsSolution (nw b) (fun t => restore (x t)) := by
  refine ⟨fun t ht i => mul_nonneg (factor_pos i).le (pos t ht i),?_⟩
  intro t ht
  rw [restore_field bp hu]
  apply hasDerivWithinAt_pi.mpr
  intro i
  exact (hasDerivWithinAt_pi.mp (dx t ht) i).const_mul (factor i)

/-- Existence and uniqueness are on the forward half-line. The definition
    of IsSolution places no conditions on the negative-time extension. -/
theorem initial_value {N : ℝ} (hn : 0 < N) (hi : N < δ_V)
    {u : State} (pos : InNonnegOrthant u) :
    ∃ x : ℝ → State, x 0 = u ∧ IsSolution N x ∧
      (∀ t : ℝ, 0 ≤ t → load4 (encode (x t)) ≤ max 2 (load4 (encode u))) ∧
      ∀ y, y 0 = u → IsSolution N y → EqOn y x (Ici 0) := by
  obtain ⟨b,hb,hu,rfl⟩ := nw_cover hn hi
  have p : ∀ i, 0 ≤ encode u i := fun i => div_nonneg (pos i) (factor_pos i).le
  obtain ⟨z,e,d,bound⟩ := forward_exists hb hu p
  refine ⟨fun t => restore (z t),by simp only [e,restore_encode],
    restore_forward hb hu d (fun t ht => (bound t ht).1),?_,?_⟩
  · intro t ht
    rw [encode_restore]
    exact (bound t ht).2
  intro y start sol t ht
  have eq := (encode_forward hb hu sol).unique d ((congrArg encode start).trans e.symm) ht
  exact (restore_encode (y t)).symm.trans (congrArg restore eq)

/-- A concrete choice of the unique forward trajectory in the chart. -/
def motion (b : ℝ) (x : Pt) : ℝ → Pt := by
  classical
  exact if h : 0 < b ∧ b < 1 ∧ ∀ i, 0 ≤ x i then
    Classical.choose (forward_exists h.1 h.2.1 h.2.2) else fun _ => x

theorem motion_spec {b : ℝ} (hb : 0 < b) (hu : b < 1) {x : Pt} (pos : ∀ i, 0 ≤ x i) :
    motion b x 0 = x ∧ Ahead b (motion b x) ∧
      ∀ t : ℝ, 0 ≤ t → motion b x t ∈ boundedRegion (max 2 (load4 x)) := by
  rw [motion,dif_pos (show 0 < b ∧ b < 1 ∧ ∀ i, 0 ≤ x i from ⟨hb,hu,pos⟩)]
  exact Classical.choose_spec (forward_exists hb hu pos)
end
end AGlob.Entry
#print axioms AGlob.Entry.initial_value
#print axioms AGlob.Entry.motion_spec
