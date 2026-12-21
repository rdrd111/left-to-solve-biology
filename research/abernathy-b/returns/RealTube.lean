import EventSecond
namespace AGlob.Entry
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

def slab (z v : Pt) (r : ℝ) : Set Pt := {w | ∀ i, |w i - z i| ≤ r*v i}

structure RealTube (b : ℝ) (z v : Pt) (r M : ℝ) : Prop where
  rp : 0 < r
  vp : ∀ i, 0 < v i
  mp : 0 ≤ M
  speed : ∀ w ∈ slab z v r, ∀ i, |rhs b w i| < v i
  bend : ∀ w ∈ slab z v r, |eventSecond b w| ≤ M

variable {b c r M : ℝ} {y : ℝ → Pt} {v : Pt}

theorem RealTube.stay (h : RealTube b (y c) v r M) (dy : Ahead b y)
    (pos : 0 < c-r) {t : ℝ} (ht : t ∈ Icc (c-r) (c+r)) : y t ∈ slab (y c) v r := by
  let a := fun s : ℝ => c + s*(t-c)
  let f := fun (i : Fin 4) s => y (a s) i
  have d (i : Fin 4) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      HasDerivAt (f i) ((t-c)*rhs b (y (a s)) i) s := by
    have ap : 0 < a s := by
      unfold a
      nlinarith only [pos,hs.1,hs.2,h.rp,mul_nonneg hs.1 (sub_nonneg.mpr ht.1),
        mul_nonneg (sub_nonneg.mpr hs.2) h.rp.le]
    have da : HasDerivAt a (t-c) s := by
      exact (show HasDerivAt a (1*(t-c)) s from (((hasDerivAt_id' s).mul_const (t-c)).const_add c)).congr_deriv (one_mul _)
    have D := hasDerivAt_pi.mp ((dy _ ap.le).hasDerivAt (Ici_mem_nhds ap)) i
    exact (D.comp s da).congr_deriv (mul_comm _ _)
  have cont (i : Fin 4) : ContinuousOn (f i) (Icc 0 1) :=
    fun s m => (d i s m).continuousAt.continuousWithinAt
  let bad := {s : ℝ | ∃ i, r*v i ≤ |f i s - y c i|}
  have closed : IsClosed (Icc 0 1 ∩ bad) := by
    unfold bad
    rw [Set.ofPred_exists,inter_iUnion]
    exact isClosed_iUnion_of_finite fun i =>
      isClosed_Icc.isClosed_le continuousOn_const ((cont i).sub continuousOn_const).abs
  intro k
  by_contra! no
  have last : f k 1 = y t k := by simp [f,a]
  obtain ⟨u,⟨hu,i,ge⟩,first⟩ := (isCompact_Icc.of_isClosed_subset closed
    (fun _ m => m.1)).exists_isLeast
    (show (Icc 0 1 ∩ bad).Nonempty from ⟨1,⟨zero_le_one,le_rfl⟩,k,by rw [last]; exact no.le⟩)
  have init : f i 0 = y c i := by simp [f,a]
  have up : 0 < u := hu.1.lt_of_ne (by
    rintro rfl
    rw [init,sub_self,abs_zero] at ge
    exact (mul_pos h.rp (h.vp i)).not_ge ge)
  obtain ⟨s,hs,e⟩ := exists_hasDerivAt_eq_slope (f i)
    (fun w => (t-c)*rhs b (y (a w)) i) up
    ((cont i).mono (Icc_subset_Icc_right hu.2))
    (fun s m => d i s ⟨m.1.le,m.2.le.trans hu.2⟩)
  have inside : y (a s) ∈ slab (y c) v r := fun j =>
    le_of_not_gt fun gt => hs.2.not_ge (first ⟨⟨hs.1.le,hs.2.le.trans hu.2⟩,j,gt.le⟩)
  have small := mul_lt_mul_of_pos_left (h.speed _ inside i) h.rp
  have dist : |t-c| ≤ r := abs_le.mpr (by constructor <;> linarith only [ht.1,ht.2])
  have bound := (mul_le_mul_of_nonneg_right dist (abs_nonneg (rhs b (y (a s)) i))).trans_lt small
  rw [← abs_mul,e,init,sub_zero,abs_div,abs_of_pos up,div_lt_iff₀ up] at bound
  exact ge.not_gt (bound.trans_le (mul_le_of_le_one_right (mul_pos h.rp (h.vp i)).le hu.2))

theorem RealTube.slope (h : RealTube b (y c) v r M) (dy : Ahead b y)
    (pos : 0 < c-r) {t : ℝ} (ht : t ∈ Icc (c-r) (c+r)) :
    acceleration b (y t) ≤ acceleration b (y c) + r*M := by
  let f := fun s => acceleration b (y s)
  let g := fun s => eventSecond b (y s)
  have aux {u w : ℝ} (l : c-r ≤ u) (k : w ≤ c+r) (lt : u < w) (width : w-u ≤ r) :
      |f w - f u| ≤ r*M := by
    have d (s : ℝ) (hs : u ≤ s) : HasDerivAt f (g s) s :=
      dy.second (pos.trans_le (l.trans hs))
    have cont : ContinuousOn f (Icc u w) :=
      fun s m => (d s m.1).continuousAt.continuousWithinAt
    obtain ⟨s,m,e⟩ := exists_hasDerivAt_eq_slope f g lt cont (fun s hs => d s hs.1.le)
    have z := h.bend _ (h.stay dy pos (t:=s) ⟨l.trans m.1.le,m.2.le.trans k⟩)
    change |g s| ≤ M at z
    rw [e,abs_div,abs_of_pos (sub_pos.mpr lt),div_le_iff₀ (sub_pos.mpr lt),mul_comm M] at z
    exact z.trans (mul_le_mul_of_nonneg_right width h.mp)
  change f t ≤ f c + r*M
  rcases lt_trichotomy t c with l|e|k
  · have z := aux ht.1 (le_add_of_nonneg_right h.rp.le) l (by linarith only [ht.1])
    linarith only [(abs_le.mp z).1]
  · rw [e]; exact le_add_of_nonneg_right (mul_nonneg h.rp.le h.mp)
  · have z := aux (sub_le_self c h.rp.le) ht.2 k (by linarith only [ht.2])
    linarith only [(abs_le.mp z).2]

theorem RealTube.correct (h : RealTube b (y c) v r M) (dy : Ahead b y)
    (pos : 0 < c-r) {m E : ℝ} (acc : acceleration b (y c) ≤ -m)
    (res : |event b (y c)| ≤ E) (bot : 0 < m-r*M) (test : E/(m-r*M) < r) :
    ∃ d : ℝ, 0 < r ∧ |event b (y c)| < r*d ∧
      ∀ s ∈ Ioo (c-r) (c+r), acceleration b (y s) ≤ -d := by
  refine ⟨m-r*M,h.rp,res.trans_lt ((div_lt_iff₀ bot).mp test),fun s hs => ?_⟩
  linarith only [acc,h.slope dy pos (Ioo_subset_Icc_self hs)]

theorem RealTube.isolation (h : RealTube b (y c) v 0.002 M) (dy : Ahead b y)
    (time : 1 ≤ c) (gap : acceleration b (y c) + 0.002*M < 0) :
    ∃ L : ℝ, 0 ≤ L ∧ acceleration b (y c) + 0.00199*L < 0 ∧
      ∀ s ∈ Ioo (c-0.00199) c, -L ≤ eventSecond b (y s) := by
  refine ⟨M,h.mp,by linarith only [gap,h.mp],fun s hs => ?_⟩
  have m : s ∈ Icc (c-0.002) (c+0.002) := by constructor <;> linarith only [hs.1,hs.2]
  exact (abs_le.mp (h.bend _ (h.stay dy (by linarith only [time]) m))).1
structure TubeTest (a : Band) (R : TimeBox) : Prop where
  closed : IsClosed R.box
  convex : Convex ℝ R.box
  model : ContinuousOn R.center (R.panel.domain a)
  radius : ∀ x ∈ R.panel.domain a, R.err x ∈ Icc (0:ℝ) 0.00046 ∧
    R.center x - R.err x ≥ 1 ∧ R.center x + R.err x ≤ 40
  data : ∀ x ∈ R.panel.domain a,
    let z := evolve x (R.center x)
    let r := R.err x
    ∃ (v : Pt) (M m E : ℝ), RealTube x.1 z v r M ∧
      acceleration x.1 z ≤ -m ∧ |event x.1 z| ≤ E ∧
      0 < m-r*M ∧ E/(m-r*M) < r ∧
      ∀ w ∈ slab z v r, event x.1 w = 0 →
        0 < peakA x.1 w ∧ 0 < w 3 ∧ ImageCheck a.window x.2 (coords x.1 w) ∧
        ∃ (u : Pt) (L : ℝ), RealTube x.1 w u 0.002 L ∧ acceleration x.1 w + 0.002*L < 0
  jacobian : ∀ b ∈ Ico (0.87899:ℝ) 1, ∃ D : Section → Section →L[ℝ] Section,
    (∀ p ∈ R.panel.slice a b, HasFDerivWithinAt (fun z => R.panel.out (b,z)) (D p)
      (R.panel.slice a b) p) ∧ (∀ p ∈ R.panel.slice a b, a.rows (D p))


theorem TubeTest.sound {a : Band} {R : TimeBox} (p : TubeTest a R)
    (ha : a ∈ bands) : PeakTest a R := by
  refine ⟨p.closed,p.convex,p.model,p.radius,?_,?_,p.jacobian⟩
  · intro x hx
    obtain ⟨v,M,m,E,h,acc,res,bot,test,_⟩ := p.data x hx
    exact h.correct (evolve_spec ha hx).2 (zero_lt_one.trans_le (p.radius x hx).2.1)
      acc res bot test
  intro x hx T hit
  obtain ⟨v,M,m,E,h,_,_,_,_,read⟩ := p.data x hx
  have dy := (evolve_spec ha hx).2
  have mem := h.stay dy (zero_lt_one.trans_le (p.radius x hx).2.1) hit.1
  obtain ⟨amp,pos,img,u,L,tube,gap⟩ := read _ mem hit.2
  exact ⟨amp,pos,img,tube.isolation dy ((p.radius x hx).2.1.trans hit.1.1) gap⟩

theorem global_from_tubes
    (central : ∀ a ∈ bands, ∃ n : ℕ, ∃ R : Fin n → TimeBox,
      (∀ b ∈ Ico (0.87899:ℝ) 1, a.contains b → ∀ p ∈ a.window.core,
        ∃ i, (b,p) ∈ (R i).box) ∧ (∀ i, TubeTest a (R i)) ∧
      ∀ i j, ((R i).panel.domain a ∩ (R j).panel.domain a).Nonempty →
        ∃ x ∈ (R i).panel.domain a ∩ (R j).panel.domain a,
          |(R i).center x - (R j).center x| + (R i).err x + (R j).err x < 0.00191)
    (progress : ∀ a ∈ bands, ∀ b ∈ Ico (0.87899:ℝ) 1, a.contains b → ProgressChecks b a.window)
    (entrance : ∀ b ∈ Ico (0.87899:ℝ) 1, EntranceChecks b)
    {b : ℝ} (hb : b ∈ Ico (0.87899:ℝ) 1) : CycleConclusion (nw b) (eq4 b) := by
  apply WideChecks.returns _ hb
  refine ⟨?_,progress,entrance⟩
  intro a ha
  obtain ⟨n,R,c,p,j⟩ := central a ha
  exact ⟨n,R,c,fun i => ((p i).sound ha).sound ha,j⟩
end
end AGlob.Entry
#print axioms AGlob.Entry.RealTube.correct
#print axioms AGlob.Entry.RealTube.isolation
#print axioms AGlob.Entry.global_from_tubes
