import Euler
namespace AGlob.Entry
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Euler
variable {F : Pt → Pt} {δ : ℝ} {x : Pt} {K : Set Pt}

/-- A common ultrafilter gives a limit for every time, including zero.
    Compactness is needed only in state space. -/
theorem simult (compact : IsCompact K) (mem : ∀ n k, path F x (size δ n) k ∈ K) :
    ∃ (l : Filter ℕ) (y : ℝ → Pt), l.NeBot ∧ l ≤ atTop ∧ y 0 = x ∧
      ∀ t, y t ∈ K ∧ Tendsto (sample F x δ t) l (𝓝 (y t)) := by
  let f := Ultrafilter.of (atTop : Filter ℕ)
  have limits (t : ℝ) : ∃ z, z ∈ K ∧ Tendsto (sample F x δ t) f (𝓝 z) := by
    have late : ∀ᶠ n in (f : Filter ℕ), sample F x δ t n ∈ K :=
      Eventually.of_forall (fun n => mem n (index δ t n))
    obtain ⟨z,hz,h⟩ := compact.ultrafilter_le_nhds (f.map (sample F x δ t))
      (by rw [Ultrafilter.coe_map,le_principal_iff]; exact late)
    exact ⟨z,hz,h⟩
  choose y hy using limits
  have zero : Tendsto (sample F x δ 0) f (𝓝 x) := by
    have e : sample F x δ 0 = fun _ => x := by funext n; simp [sample,index,path]
    rw [e]; exact tendsto_const_nhds
  exact ⟨f,y,inferInstance,Ultrafilter.of_le _,tendsto_nhds_unique (hy 0).2 zero,hy⟩

theorem grid_dist {i j k : ℕ} {h : ℝ} (hp : 0 ≤ h) (m : k ∈ uIcc i j) :
    |(k:ℝ)*h-i*h| ≤ |(j:ℝ)*h-i*h| := by
  rw [← Real.dist_eq,← Real.dist_eq]
  have ord : Monotone (fun u : ℕ => (u:ℝ)*h) := fun _ _ e =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e) hp
  have mid : (k:ℝ)*h ∈ uIcc ((i:ℝ)*h) ((j:ℝ)*h) := by
    rcases mem_uIcc.mp m with u|u
    · exact mem_uIcc.mpr (Or.inl ⟨ord u.1,ord u.2⟩)
    · exact mem_uIcc.mpr (Or.inr ⟨ord u.1,ord u.2⟩)
  simpa only [dist_comm ((i:ℝ)*h)] using
    Real.dist_le_of_mem_uIcc mid (left_mem_uIcc (a:=(i:ℝ)*h) (b:=(j:ℝ)*h))

theorem differentiate (d : 0 < δ) (cont : Continuous F)
    {C : ℝ} (cp : 0 < C) (bd : ∀ n k, ‖F (path F x (size δ n) k)‖ ≤ C)
    {l : Filter ℕ} [l.NeBot] (top : l ≤ atTop) {y : ℝ → Pt}
    (lim : ∀ t, Tendsto (sample F x δ t) l (𝓝 (y t))) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt y (F (y t)) (Ici 0) t := by
  rw [hasDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hp
  obtain ⟨r,rp,close⟩ := Metric.continuousAt_iff.mp
    (cont.continuousAt (x:=y t)) ε hp
  have ball : ∀ᶠ s in 𝓝 t, s ∈ Metric.ball t (r/2/C) :=
    Metric.ball_mem_nhds t (div_pos (half_pos rp) cp)
  filter_upwards [eventually_mem_nhdsWithin,ball.filter_mono nhdsWithin_le_nhds] with s hs near
  have sm : C*|s-t| < r/2 := by
    rw [mul_comm,← Real.dist_eq]
    exact (lt_div_iff₀ cp).mp near
  have dt := ((time_close d (show 0 ≤ s from hs)).sub (time_close d ht)).mono_left top
  have lim1 := (((lim s).sub (lim t)).sub (dt.smul_const (F (y t)))).norm
  have lim2 := dt.abs.const_mul ε
  rw [Real.norm_eq_abs]
  apply le_of_tendsto_of_tendsto lim1 lim2
  filter_upwards [(dt.abs.const_mul C).eventually (gt_mem_nhds sm),
    Metric.tendsto_nhds.mp (lim t) (r/2) (half_pos rp)] with n small ne
  have h := (size_mem d n).1.le
  apply increment (F:=F) (x:=x) (i:=index δ t n) (j:=index δ s n) h
  intro k hk
  rw [← dist_eq_norm]
  apply (close _).le
  apply (dist_triangle _ (sample F x δ t n) _).trans_lt
  have base := (speed h (bd n) (index δ t n) k).trans
    (mul_le_mul_of_nonneg_left (grid_dist h hk) cp.le)
  exact (add_lt_add (base.trans_lt small) ne).trans_eq (add_halves r)

/-- An invariant compact set for every sufficiently short Euler step
    supplies a global forward solution, with no imported ODE existence axiom. -/
theorem exists_path (cont : Continuous F) (cap : IsCompact K) (init : x ∈ K)
    (d : 0 < δ) (step : ∀ h ∈ Icc (0:ℝ) δ, ∀ z ∈ K, z + h • F z ∈ K) :
    ∃ y : ℝ → Pt, y 0 = x ∧ ∀ t : ℝ, 0 ≤ t →
      y t ∈ K ∧ HasDerivWithinAt y (F (y t)) (Ici 0) t := by
  have mem (n k : ℕ) : path F x (size δ n) k ∈ K := by
    induction k with
    | zero => exact init
    | succ k ih => exact step _ ⟨(size_mem d n).1.le,(size_mem d n).2⟩ _ ih
  obtain ⟨l,y,ne,top,first,hy⟩ := simult cap mem
  obtain ⟨A,hA⟩ := cap.bddAbove_image cont.norm.continuousOn
  have bp : 0 < max 1 A := zero_lt_one.trans_le (le_max_left _ _)
  have speed (n k : ℕ) : ‖F (path F x (size δ n) k)‖ ≤ max 1 A :=
    (hA ⟨_,mem n k,rfl⟩).trans (le_max_right _ _)
  exact ⟨y,first,fun t ht => ⟨(hy t).1,differentiate d cont bp speed top (fun u => (hy u).2) ht⟩⟩
end Euler

theorem forward_exists {b : ℝ} (hb : 0 < b) (hu : b < 1)
    {x : Pt} (pos : ∀ i, 0 ≤ x i) :
    ∃ y : ℝ → Pt, y 0 = x ∧ Ahead b y ∧
      ∀ t : ℝ, 0 ≤ t → y t ∈ boundedRegion (max 2 (load4 x)) := by
  let M := max 2 (load4 x)
  obtain ⟨δ,d,step⟩ := step_invariant hb hu (show 2 ≤ M from le_max_left _ _)
  have init : x ∈ boundedRegion M := ⟨pos,le_max_right _ _⟩
  have c : Continuous (rhs b) := field_cont .up b 0
  obtain ⟨y,h,g⟩ := Euler.exists_path c (bounded_compact M) init d step
  exact ⟨y,h,fun t ht => (g t ht).2,fun t ht => (g t ht).1⟩
end
end AGlob.Entry
#print axioms AGlob.Entry.Euler.exists_path
#print axioms AGlob.Entry.forward_exists
