import Attraction
namespace AGlob.Entry
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

open Bio.oncolytic_virotherapy_abernathy_conjecture

theorem shift_nat {x : ℝ → Pt} {T : ℝ} (per : ∀ t, x (t+T) = x t)
    (t : ℝ) (n : ℕ) : x (t+n*T) = x t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,per,ih]

theorem late_repeat {x : ℝ → Pt} {T : ℝ} (hp : 0 < T) (per : ∀ t, x (t+T) = x t)
    (t : ℝ) : ∃ᶠ s in atTop, x s = x t := by
  apply frequently_atTop.mpr
  intro u
  obtain ⟨n,hn⟩ := exists_nat_gt ((u-t)/T)
  rw [div_lt_iff₀ hp] at hn
  exact ⟨t+n*T,by linarith,shift_nat per t n⟩

theorem period_image {x : ℝ → Pt} {T : ℝ} (hp : 0 < T) (per : ∀ t, x (t+T) = x t) :
    Set.range x = x '' Icc 0 T := by
  refine Subset.antisymm ?_ (image_subset_range _ _)
  rintro _ ⟨t,rfl⟩
  let k := ⌊t/T⌋
  have shift (u : ℝ) (i : ℤ) : x (u+i*T) = x u := by
    induction i using Int.induction_on with
    | zero => simp
    | succ i ih => rw [Int.cast_add,Int.cast_one,add_mul,one_mul,← add_assoc,per,ih]
    | pred i ih =>
      rw [← per (u+_ * T),Int.cast_sub,Int.cast_one,sub_mul,one_mul,
        ← add_sub_assoc,sub_add_cancel,ih]
  have low : (k:ℝ)*T ≤ t := (le_div_iff₀ hp).mp (Int.floor_le _)
  have hi : t < ((k:ℝ)+1)*T := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
  refine ⟨t-k*T,⟨by linarith,by linarith⟩,?_⟩
  exact (shift (t-k*T) k).symm.trans (by rw [sub_add_cancel])

structure PeriodicData (N T : ℝ) (x : ℝ → State) : Prop where
  sol : IsSolution N x
  pos : 0 < U (x 0)
  time : 0 < T
  period : ∀ t, x (t+T) = x t
  varying : ∃ t, x t ≠ x 0

variable {N T : ℝ} {x : ℝ → State}
theorem PeriodicData.no_limit (a : PeriodicData N T x) (q : Pt) :
    ¬ Tendsto x atTop (𝓝 q) := by
  intro h
  have same (t : ℝ) : q = x t :=
    tendsto_nhds_unique_of_frequently_eq h tendsto_const_nhds (late_repeat a.time a.period t)
  obtain ⟨t,neq⟩ := a.varying
  exact neq ((same t).symm.trans (same 0))

theorem PeriodicData.deriv (a : PeriodicData N T x) (t : ℝ) :
    HasDerivAt x (Bio.oncolytic_virotherapy_abernathy_conjecture.rhs N (x t)) t := by
  obtain ⟨n,hn⟩ := exists_nat_gt (-t/T)
  rw [div_lt_iff₀ a.time] at hn
  have p : 0 < t+n*T := by linarith
  have d := ((a.sol.2 _ p.le).hasDerivAt (Ici_mem_nhds p)).comp_add_const t (n*T)
  simpa only [shift_nat a.period] using d

theorem PeriodicData.compact (a : PeriodicData N T x) : IsCompact (Set.range x) := by
  rw [period_image a.time a.period]
  exact isCompact_Icc.image (continuous_iff_continuousAt.mpr (fun t => (a.deriv t).continuousAt))

theorem PeriodicData.omega (a : PeriodicData N T x) : omega4 x ⊆ Set.range x := by
  intro p hp
  exact mem_of_late hp a.compact.isClosed (Eventually.of_forall (fun t => ⟨t,rfl⟩))

/-- No stability premise is needed for uniqueness of the periodic orbit.
    The box tests are still hypotheses. -/
theorem periodic_unique {b : ℝ} (hb : 0.87899 ≤ b) (hu : b < 1)
    {W : Window} {P : Section → Section} {d : Section → Section → ℝ}
    (entry : EntryTests b) (checks : ReturnTests b W P d)
    {y : ℝ → State} {S : ℝ} (a : PeriodicData (nw b) T x)
    (c : PeriodicData (nw b) S y) :
    ∃ τ : ℝ, ∀ t : ℝ, x t = y (t+τ) := by
  obtain ⟨p,_,_,unique,_,_,f,anchor,_,_,_,hf⟩ :=
    cycle_in_limit hb hu a.sol a.pos (a.no_limit _) entry checks
  obtain ⟨q,hq,eq,_,_,_,g,anchor',_,_,_,hg⟩ :=
    cycle_in_limit hb hu c.sol c.pos (c.no_limit _) entry checks
  rw [unique q hq eq] at anchor'
  obtain ⟨u,eu⟩ := a.omega (hf 0).2.1
  obtain ⟨v,ev⟩ := c.omega (hg 0).2.1
  have same : state b (normX b (x (0+u))) = state b (normX b (y (0+v))) := by
    rw [zero_add,zero_add,eu,ev,anchor,anchor']
  have k := common_cycle (f:=fun t => x (t+u)) (g:=fun t => y (t+v))
    (by linarith : 0 < b) hu a.compact c.compact
    (fun t => ⟨⟨t+u,rfl⟩,(a.deriv _).comp_add_const t u⟩)
    (fun t => ⟨⟨t+v,rfl⟩,(c.deriv _).comp_add_const t v⟩) same
  refine ⟨v-u,fun t => ?_⟩
  have e : x (t-u+u) = y (t-u+v) := congrFun k (t-u)
  rw [sub_add_cancel,show t-u+v=t+(v-u) by ring] at e
  exact e
end
end AGlob.Entry
#print axioms AGlob.Entry.periodic_unique
