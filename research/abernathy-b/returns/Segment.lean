import Uniqueness
import Mathlib.Analysis.ODE.Gronwall
namespace AGlob.Entry
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- Motion in the coordinates (U,Y,Z,W) on a closed interval. -/
def Walk (b : ℝ) (x : ℝ → Pt) (T : ℝ) :=
  ∀ t ∈ Icc 0 T, HasDerivWithinAt x (rhs b (x t)) (Icc 0 T) t

def Ahead (b : ℝ) (x : ℝ → Pt) :=
  ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x (rhs b (x t)) (Ici 0) t

variable {b T H : ℝ} {x y : ℝ → Pt}

theorem orbit.ahead (a : orbit b x) : Ahead b x :=
  fun t _ => (a t).hasDerivWithinAt

theorem Ahead.walk (a : Ahead b x) (t : ℝ) : Walk b x t :=
  fun s hs => (a s hs.1).mono Icc_subset_Ici_self

theorem Ahead.shift (a : Ahead b x) {u : ℝ} (hu : 0 ≤ u) :
    Ahead b (fun t => x (u+t)) := by
  intro t ht
  have move : MapsTo (fun s => u+s) (Ici 0) (Ici 0) := fun _ h => add_nonneg hu h
  have d := (a _ (add_nonneg hu ht)).scomp t
    (((hasDerivAt_id' t).const_add u).hasDerivWithinAt) move
  rw [one_smul] at d
  exact d

theorem Walk.cont (a : Walk b x T) : ContinuousOn x (Icc 0 T) :=
  fun t ht => (a t ht).continuousWithinAt

theorem Walk.right (a : Walk b x T) {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt x (rhs b (x t)) (Ici t) t := by
  apply (a t ⟨ht.1,ht.2.le⟩).mono_of_mem_nhdsWithin
  exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨Iio T,Iio_mem_nhds ht.2,fun _ h => ⟨ht.1.trans h.2,le_of_lt h.1⟩⟩

/-- Gronwall comparison until the prescribed time, given bounds on
    [0,T). No a priori estimate at the right endpoint is used. -/
theorem Walk.estimate (a : Walk b x H) (d : Walk b y H)
    {K : ℝ} (hk : 1 ≤ K) (hp : 0 ≤ T) (th : T ≤ H)
    (bound : ∀ t ∈ Ico 0 T, ‖x t‖ ≤ K ∧ ‖y t‖ ≤ K) :
    dist (x T) (y T) ≤ dist (x 0) (y 0) * Real.exp ((30*K+4)*T) := by
  have sub : Icc (0:ℝ) T ⊆ Icc 0 H := Icc_subset_Icc_right th
  have sub' : Ico (0:ℝ) T ⊆ Ico 0 H :=
    fun _ ht => ⟨ht.1,lt_of_lt_of_le ht.2 th⟩
  have e := norm_le_gronwallBound_of_norm_deriv_right_le
    (f:=fun t => x t-y t) (f':=fun t => rhs b (x t)-rhs b (y t))
    (K:=30*K+4) (ε:=0) (δ:=‖x 0-y 0‖)
    ((a.cont.mono sub).sub (d.cont.mono sub))
    (fun t ht => (a.right (sub' ht)).sub (d.right (sub' ht))) le_rfl
    (fun t ht => by rw [add_zero]; exact rhs_lip b hk (bound t ht).1 (bound t ht).2)
    T (right_mem_Icc.mpr hp)
  simpa only [dist_eq_norm,gronwallBound_ε0,sub_zero] using e

theorem Walk.unique (a : Walk b x T) (d : Walk b y T)
    (init : x 0 = y 0) : EqOn x y (Icc 0 T) := by
  obtain ⟨A,hA⟩ := isCompact_Icc.bddAbove_image a.cont.norm
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image d.cont.norm
  intro v hv
  have est := a.estimate d (le_max_left 1 (max A B)) hv.1 hv.2 (by
    intro t ht
    have mem : t ∈ Icc 0 T := ⟨ht.1,ht.2.le.trans hv.2⟩
    exact ⟨(hA ⟨t,mem,rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hB ⟨t,mem,rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))⟩)
  simpa [init] using est

/-- Uniform tracking on a fixed compact time interval for all nearby
    initial points. The bound depends only on the reference path. -/
theorem Walk.shadow (a : Walk b y H) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, Walk b x H → dist (x 0) (y 0) < δ →
      ∀ t ∈ Icc 0 H, dist (x t) (y t) < ε := by
  obtain ⟨A,hA⟩ := isCompact_Icc.bddAbove_image a.cont.norm
  let K := max 1 (A+1)
  let L := 30*K+4
  let R := min 1 ε
  have hk : 1 ≤ K := le_max_left _ _
  have pl : 0 ≤ L := by unfold L; linarith
  have pr : 0 < R := lt_min zero_lt_one he
  refine ⟨R/Real.exp (L*H),div_pos pr (Real.exp_pos _),?_⟩
  intro x d near t ht
  by_contra! h
  let B := {v | R ≤ dist (x v) (y v)}
  have closed : IsClosed (Icc 0 H ∩ B) :=
    ((show ContinuousOn (fun v => dist (x v) (y v)) (Icc 0 H) by simpa only [dist_eq_norm,Pi.sub_apply] using (d.cont.sub a.cont).norm)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have ne : (Icc 0 H ∩ (Icc 0 H ∩ B)).Nonempty :=
    ⟨t,ht,ht,(min_le_right _ _).trans h⟩
  obtain ⟨s,⟨hs,_,bad⟩,first⟩ := (isCompact_Icc.inter_right closed).exists_isLeast ne
  have est := d.estimate a hk hs.1 hs.2 (by
    intro v hv
    have iv : v ∈ Icc 0 H := ⟨hv.1,hv.2.le.trans hs.2⟩
    have close : dist (x v) (y v) < R :=
      lt_of_not_ge (fun ge => hv.2.not_ge (first ⟨iv,iv,ge⟩))
    have cap : ‖y v‖ + 1 ≤ K :=
      (add_le_add_left (hA ⟨v,iv,rfl⟩) 1).trans (le_max_right _ _)
    rw [dist_eq_norm] at close
    exact ⟨(norm_le_norm_sub_add _ (y v)).trans (by
      linarith only [cap,close,show R ≤ 1 from min_le_left _ _]),by linarith⟩)
  have ex := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 pl)
  exact (show R ≤ dist (x s) (y s) from bad).not_gt
    (est.trans_lt ((mul_le_mul_of_nonneg_left ex dist_nonneg).trans_lt
      ((lt_div_iff₀ (Real.exp_pos _)).mp near)))

end
end AGlob.Entry
#print axioms AGlob.Entry.Walk.shadow
