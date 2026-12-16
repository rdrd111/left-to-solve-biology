import Weighted
namespace AGlob.Entry
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- A map on K with a common derivative bound on finitely many closed
    convex pieces. Its derivatives need not agree across their faces. -/
structure PieceBounds (a : Band) (K : Set Section) (P : Section → Section)
    {ι : Type} (B : ι → Set Section) : Prop where
  cover : ∀ p ∈ K, ∃ i, p ∈ B i
  closed : ∀ i, IsClosed (B i)
  convex : ∀ i, Convex ℝ (B i)
  rows : ∀ i, ∃ D : Section → Section →L[ℝ] Section,
    (∀ p ∈ B i, HasFDerivWithinAt P (D p) (B i) p) ∧ (∀ p ∈ B i, a.rows (D p))

variable {a : Band} {K : Set Section} {P : Section → Section}
  {ι : Type} [Finite ι] {B : ι → Set Section}

theorem PieceBounds.near (h : PieceBounds a K P B) {p : Section} (_hp : p ∈ K) :
    ∀ᶠ q in 𝓝[K] p, a.gauge (P q) (P p) ≤ 0.999998 * a.gauge q p := by
  have common : ∀ᶠ q in 𝓝 p, ∀ i, q ∈ B i → p ∈ B i := by
    apply eventually_all.mpr
    intro i
    by_cases m : p ∈ B i
    · exact Eventually.of_forall fun _ _ => m
    filter_upwards [(h.closed i).isOpen_compl.eventually_mem m] with q miss hq
    exact (miss hq).elim
  filter_upwards [common.filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with q both hq
  obtain ⟨i,hi⟩ := h.cover q hq
  obtain ⟨D,d,t⟩ := h.rows i
  exact Band.panel_bound (h.convex i) d t hi (both i hi)

theorem PieceBounds.scale_cont (h : PieceBounds a K P B) :
    ContinuousOn (fun p => a.scale (P p)) K := by
  intro p hp
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have upper : Tendsto (fun q => 0.999998 * ‖a.scale q - a.scale p‖) (𝓝[K] p) (𝓝 0) := by
    have e := (tendsto_iff_norm_sub_tendsto_zero.mp
      (a.scale.continuous.continuousWithinAt (x:=p) (s:=K)).tendsto).const_mul (0.999998:ℝ)
    simpa only [mul_zero] using e
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ upper
  simpa only [Band.gauge,map_sub] using h.near hp

theorem PieceBounds.gap (h : PieceBounds a K P B) :
    ContinuousOn (fun p => a.gauge p (P p)) K := by
  simp only [Band.gauge,map_sub]
  exact (a.scale.continuous.continuousOn.sub h.scale_cont).norm

/-- Extend the finite difference estimate along a segment. At its last
    valid point one can advance within a common piece. There is no loss
    of the contraction factor as the number of pieces grows. -/
theorem PieceBounds.bound (h : PieceBounds a K P B) (cv : Convex ℝ K)
    {p q : Section} (hp : p ∈ K) (hq : q ∈ K) :
    a.gauge (P p) (P q) ≤ 0.999998 * a.gauge p q := by
  let z := fun t : ℝ => q + t • (p-q)
  let C := 0.999998 * a.gauge p q
  let f := fun t : ℝ => a.gauge (P (z t)) (P q)
  let E := {t : ℝ | t ∈ Icc (0:ℝ) 1 ∧ f t ≤ C*t}
  have first : z 0 = q := by simp [z]
  have last : z 1 = p := by simp [z]
  have mem : MapsTo z (Icc 0 1) K := fun _ h => cv.add_smul_sub_mem hq hp h
  have cz : Continuous z := by unfold z; fun_prop
  have cf : ContinuousOn f (Icc (0:ℝ) 1) := by
    simp only [f,Band.gauge,map_sub]
    exact ((h.scale_cont.comp cz.continuousOn mem).sub continuousOn_const).norm
  have closed : IsClosed E := isClosed_Icc.isClosed_le cf (continuous_const.mul continuous_id).continuousOn
  have compact : IsCompact E := isCompact_Icc.of_isClosed_subset closed (fun _ hx => hx.1)
  have he : (0:ℝ) ∈ E := ⟨left_mem_Icc.mpr zero_le_one,by simp [f,first,Band.gauge]⟩
  obtain ⟨u,hu,top⟩ := compact.exists_isMaxOn ⟨0,he⟩ continuous_id.continuousOn
  have endpt : u = 1 := by
    apply hu.1.2.eq_or_lt.resolve_right
    intro lt
    have step : ∀ᶠ t in 𝓝[>] u, t ∈ Icc (0:ℝ) 1 ∧ u < t := by
      filter_upwards [eventually_mem_nhdsWithin,
        (gt_mem_nhds lt : ∀ᶠ t in 𝓝 u, t < 1).filter_mono nhdsWithin_le_nhds] with t gt hi
      exact ⟨⟨hu.1.1.trans (le_of_lt gt),hi.le⟩,gt⟩
    have tz : Tendsto z (𝓝[>] u) (𝓝[K] (z u)) :=
      tendsto_nhdsWithin_iff.mpr ⟨cz.continuousWithinAt,step.mono fun _ e => mem e.1⟩
    obtain ⟨v,⟨hv,uv⟩,ineq⟩ := (step.and (tz.eventually (h.near (mem hu.1)))).exists
    have val : a.gauge (z v) (z u) = (v-u) * a.gauge p q := by
      have sub : z v - z u = (v-u) • (p-q) := by
        unfold z
        rw [add_sub_add_left_eq_sub,sub_smul]
      rw [Band.gauge,sub,map_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr uv.le)]
      rfl
    rw [val] at ineq
    have tri : f v ≤ a.gauge (P (z v)) (P (z u)) + f u := by
      unfold f Band.gauge
      simp only [map_sub]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    have good : f v ≤ C*v := by
      have pre : f u ≤ C * u := hu.2
      unfold C at pre ⊢
      linarith only [tri,ineq,pre]
    exact uv.not_ge (top (show v ∈ E from ⟨hv,good⟩))
  have ee := hu.2
  rw [endpt,mul_one] at ee
  unfold f at ee
  rwa [last] at ee

theorem PieceBounds.shrink (h : PieceBounds a K P B) (cv : Convex ℝ K)
    (p : Section) (hp : p ∈ K) (q : Section) (hq : q ∈ K) (ne : p ≠ q) :
    a.gauge (P p) (P q) < a.gauge p q :=
  (h.bound cv hp hq).trans_lt (mul_lt_of_lt_one_left (a.gauge_pos ne) (by norm_num))
end
end AGlob.Entry
#print axioms AGlob.Entry.PieceBounds.gap
#print axioms AGlob.Entry.PieceBounds.bound
