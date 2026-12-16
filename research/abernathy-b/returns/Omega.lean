import Mesh
namespace AGlob.Entry
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- Times tending to infinity along which the entry state tends to x. -/
def entryFilter (y : ℝ → Pt) (x : Pt) := atTop ⊓ comap y (𝓝 x)

theorem entryFilter_ne {y : ℝ → Pt} {x : Pt} (c : MapClusterPt x atTop y) :
    (entryFilter y x).NeBot := by
  apply Filter.neBot_iff.mpr
  intro e
  have em : (∅ : Set ℝ) ∈ entryFilter y x := by rw [e]; simp
  obtain ⟨A,hA,B,hB,eq⟩ := mem_inf_iff.mp em
  obtain ⟨U,hU,sub⟩ := mem_comap.mp hB
  obtain ⟨v,hv,va⟩ := ((mapClusterPt_iff_frequently.mp c U hU).and_eventually
    (show ∀ᶠ v in atTop, v ∈ A from hA)).exists
  have : v ∈ (∅ : Set ℝ) := eq.symm ▸ (show v ∈ A ∩ B from ⟨va,sub hv⟩)
  exact this

theorem limit_shift {y : ℝ → Pt} {x : Pt} (c : MapClusterPt x atTop y)
    (compact : ∃ B : Set Pt, IsCompact B ∧ ∀ t, 0 ≤ t → y t ∈ B)
    {T : ℝ} (ht : 0 ≤ T) :
    ∃ z ∈ omega4 y, MapClusterPt z (entryFilter y x) (fun v => y (v+T)) := by
  have := entryFilter_ne c
  obtain ⟨B,hB,bnd⟩ := compact
  have tv : Tendsto (fun v => v+T) (entryFilter y x) atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.mono_left inf_le_left)
  have late : ∀ᶠ v in entryFilter y x, y (v+T) ∈ B :=
    ((eventually_ge_atTop (0:ℝ)).filter_mono (show entryFilter y x ≤ atTop from inf_le_left)).mono
      (fun v hv => bnd _ (add_nonneg hv ht))
  obtain ⟨z,_,hz⟩ := hB.exists_mapClusterPt_of_frequently late.frequently
  exact ⟨z,MapClusterPt.of_comp tv hz,hz⟩

theorem Carries.limit {F : Pt → Pt} {A B : Set Pt} {T : ℝ} {y : ℝ → Pt} {x z : Pt}
    (c : Carries F T A B) (dy : ∀ t, 0 < t → HasDerivAt y (F (y t)) t)
    (start : A ∈ 𝓝 x) (hz : MapClusterPt z (entryFilter y x) (fun v => y (v+T))) :
    z ∈ closure B := by
  have near : Tendsto y (entryFilter y x) (𝓝 x) := tendsto_comap.mono_left inf_le_right
  have pos : ∀ᶠ v in entryFilter y x, 0 < v :=
    (eventually_gt_atTop (0:ℝ)).filter_mono inf_le_left
  by_contra hn
  have out := mapClusterPt_iff_frequently.mp hz _ (isClosed_closure.isOpen_compl.mem_nhds hn)
  obtain ⟨v,hv,hp,ha⟩ := (out.and_eventually (pos.and (near.eventually start))).exists
  exact hv (subset_closure (c.2 y dy v hp ha))

open Bio.oncolytic_virotherapy_abernathy_conjecture

/-- A single actual limit point is enclosed by every refinement of the mesh.
    No assumption of exact attainment of the section is needed. -/
theorem omega_transport {b : ℝ} (hb : 0.87899 ≤ b) (hu : b < 1)
    {x : ℝ → State} (hs : IsSolution (nw b) x) (h0 : 0 < U (x 0))
    (nt : ¬ Tendsto x atTop (𝓝 (eq4 b))) :
    ∃ m a, Kept m a ∧ ∃ r s t, a.contains b r s t ∧ (m = .low → 0 < amp b r) ∧
      let F := field m b r
      let u := input m b r s t
      let y := fun v => chart m b r (normX b (x v))
      ∀ T ∈ Ioc (0:ℝ) (1/1024), ∃ z ∈ omega4 y,
        MapClusterPt z (entryFilter y u) (fun v => y (v+T)) ∧
        ∀ (n : ℕ) (h : ℝ), 0 < h → n*h = T → dist z (march F u h n) ≤ 21500*h^2 := by
  obtain ⟨m,a,k,r,s,t,mem,pa,dy,vis⟩ := arc_entry hb hu hs h0 nt
  refine ⟨m,a,k,r,s,t,mem,pa,?_⟩
  intro F u y T ht
  have cmp : ∃ B : Set Pt, IsCompact B ∧ ∀ v, 0 ≤ v → y v ∈ B := by
    obtain ⟨B,hB,bnd⟩ := (wide_arc (by linarith : 0 < b) hu hs h0).compact
    exact ⟨_,hB.image (chart_cont m b r),fun v hv => ⟨_,bnd v hv,rfl⟩⟩
  have cl : MapClusterPt u atTop y := mapClusterPt_iff_frequently.mpr vis
  obtain ⟨z,hz,late⟩ := limit_shift cl cmp ht.1.le
  refine ⟨z,hz,late,?_⟩
  intro n h hp e
  have c := kept_mesh n hb hu k mem pa hp.le (e.le.trans ht.2)
  dsimp only at c
  rw [e] at c
  exact Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall
    (c.limit dy (Metric.ball_mem_nhds _ (pow_pos hp 2)) late))
end
end AGlob.Entry
#print axioms AGlob.Entry.omega_transport
