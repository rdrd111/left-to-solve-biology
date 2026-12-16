import Lipschitz
namespace AGlob.Entry
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

def Tile.ordered (a : Tile) : Prop :=
  a.beta.l ≤ a.beta.h ∧ a.r.l ≤ a.r.h ∧ a.s.l ≤ a.s.h ∧ a.t.l ≤ a.t.h

theorem Plan.parent {b r s t : ℝ} {a z : Tile} {p : Plan}
    (ord : a.ordered) (k : p.retained a z) (mem : z.contains b r s t) :
    a.contains b r s t := by
  induction p generalizing a with
  | keep => rw [Plan.retained] at k; exact k ▸ mem
  | drop => contradiction
  | fork j p q ih ik =>
    have lifts {u : B} {x : ℝ} (h : u.l ≤ u.h) :
        (u.left.holds x → u.holds x) ∧ (u.right.holds x → u.holds x) := by
      have l : u.l ≤ u.mid := by unfold B.mid; omega
      have v : u.mid ≤ u.h := by unfold B.mid; omega
      exact ⟨fun w => ⟨w.1,w.2.trans (Nat.cast_le.mpr v)⟩,
        fun w => ⟨(Nat.cast_le.mpr l).trans w.1,w.2⟩⟩
    obtain ⟨hb,hr,hs,ht⟩ := ord
    have both : (a.split j).1.ordered ∧ (a.split j).2.ordered := by
      cases j <;> simp only [Tile.split,Tile.ordered,B.left,B.right,B.mid] <;> omega
    rw [Plan.retained] at k
    rcases k with k|k
    · obtain ⟨b',r',s',t'⟩ := ih both.1 k
      cases j with
      | beta => exact ⟨(lifts hb).1 b',r',s',t'⟩
      | r => exact ⟨b',(lifts hr).1 r',s',t'⟩
      | s => exact ⟨b',r',(lifts hs).1 s',t'⟩
      | t => exact ⟨b',r',s',(lifts ht).1 t'⟩
    · obtain ⟨b',r',s',t'⟩ := ik both.2 k
      cases j with
      | beta => exact ⟨(lifts hb).2 b',r',s',t'⟩
      | r => exact ⟨b',(lifts hr).2 r',s',t'⟩
      | s => exact ⟨b',r',(lifts hs).2 s',t'⟩
      | t => exact ⟨b',r',s',(lifts ht).2 t'⟩

theorem seed_bounds {b r s t : ℝ} {a : Tile} {m : Mode}
    (k : Kept m a) (mem : a.contains b r s t) :
    r ∈ Icc (0:ℝ) 1 ∧ s ∈ Icc (0:ℝ) (match m with | .up => 1.4 | .low => 2.4) ∧
    t ∈ Icc (0:ℝ) (match m with | .up => 1 | .low => 0.3) := by
  obtain ⟨i,_,hi,w⟩ := k
  have ord : (root m i).ordered := by
    cases m <;> norm_num [Tile.ordered,root,tenth,S]
  obtain ⟨_,hr,hs,ht⟩ := Plan.parent ord w mem
  have ii : (i:ℝ)+1 ≤ 10 := by exact_mod_cast hi
  refine ⟨⟨mem.2.1.nn,?_⟩,⟨mem.2.2.1.nn,?_⟩,⟨mem.2.2.2.nn,?_⟩⟩
  · cases m <;> norm_num [root,tenth,B.holds,S] at hr <;> linarith only [ii,hr.2]
  · cases m <;> norm_num [root,B.holds,S] at hs ⊢ <;> linarith only [hs.2]
  · cases m <;> norm_num [root,B.holds,S] at ht ⊢ <;> linarith only [ht.2]

private theorem trough_input {b r s t : ℝ} (hb : 0.87899 ≤ b) (hu : b < 1)
    (pa : 0 < amp b r) (hr : r ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 2.4)
    (ht : t ∈ Icc (0:ℝ) 0.3) : amp b r ≤ 1 ∧ ‖input .low b r s t‖ ≤ 1.4 := by
  obtain ⟨p,q,v,h,eq⟩ := param_bounds hb hu
  let L := vR b-amp b r
  have large : 0 ≤ qw b-0.09 := le_of_not_gt (fun hn =>
    pa.not_ge (mul_nonpos_of_nonpos_of_nonneg hn.le hr.1))
  have small : amp b r ≤ qw b-0.09 := mul_le_of_le_one_right large hr.2
  have lo : 0.09 + shiftQ b ≤ L := by unfold L; linarith only [eq,small]
  have lp : 0 < L := by linarith only [lo,h.1]
  have hi : L ≤ 2 := by unfold L; linarith only [v.2,pa]
  have fl : 0 ≤ 1-shiftQ b/L := sub_nonneg.mpr ((div_le_iff₀ lp).mpr (by linarith))
  have fu : 1-shiftQ b/L ≤ 1 := sub_le_self _ (div_nonneg h.1 lp.le)
  have fz : |(1-shiftQ b/L)*(s-1)| ≤ 2 := by
    rw [abs_mul,abs_of_nonneg fl]
    exact (mul_le_of_le_one_left (abs_nonneg _) fu).trans (abs_le.mpr
      ⟨by linarith only [hs.1],by linarith only [hs.2]⟩)
  have en : 0 ≤ (1-b)*(dd+qw b)/L :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hu.le) (add_nonneg dd_pos.le q.1)) lp.le
  have eu : (1-b)*(dd+qw b)/L ≤ 8 := by
    apply (div_le_iff₀ lp).mpr
    have d : dd ≤ 4 := by norm_num [dd]
    have w := mul_le_mul_of_nonneg_left (show dd+qw b ≤ 5 by linarith only [d,q.2])
      (sub_nonneg.mpr hu.le)
    linarith only [w,lo,h.1,hb]
  have g : 13 ≤ gg := by norm_num [gg,dd,ff]
  have gu : gg ≤ 14 := by norm_num [gg,dd,ff]
  have gn := mul_nonneg gg_pos.le (mul_nonneg p.1 ht.1)
  have gt := mul_le_mul gu (mul_le_mul p.2 ht.2 ht.1 zero_le_one)
    (mul_nonneg p.1 ht.1) (by norm_num)
  have dl : 13 ≤ gg*(1+amp b r*t) := g.trans
    (le_mul_of_one_le_right gg_pos.le (le_add_of_nonneg_right (mul_nonneg pa.le ht.1)))
  have dp : 0 < gg*(1+amp b r*t) := by linarith only [dl]
  have u : |((1-shiftQ b/L)*(s-1)-(1-b)*(dd+qw b)/L-gg*(pw b*t)) /
      (gg*(1+amp b r*t))| ≤ 1.4 := by
    rw [abs_div,abs_of_pos dp,div_le_iff₀ dp,abs_le]
    constructor <;> linarith only [(abs_le.mp fz).1,(abs_le.mp fz).2,en,eu,gn,gt,dl]
  have w : |t*L-1| ≤ 1.4 := abs_le.mpr
    ⟨by linarith only [mul_nonneg ht.1 lp.le],
     by linarith only [mul_le_mul ht.2 hi lp.le (by norm_num : (0:ℝ) ≤ 0.3)]⟩
  refine ⟨by linarith only [small,q.2],(pi_norm_le_iff_of_nonneg (by norm_num)).mpr ?_⟩
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact u
  · norm_num [input]
  · change |s-1| ≤ 1.4
    exact abs_le.mpr ⟨by linarith only [hs.1],by linarith only [hs.2]⟩
  · exact w

theorem kept_input {m : Mode} {a : Tile} {b r s t : ℝ}
    (hb : 0.87899 ≤ b) (hu : b < 1) (k : Kept m a) (mem : a.contains b r s t)
    (pa : m = .low → 0 < amp b r) :
    Range m b r ∧ ‖input m b r s t‖ ≤ 1.4 := by
  obtain ⟨hr,hs,ht⟩ := seed_bounds k mem
  cases m with
  | low =>
    obtain ⟨u,n⟩ := trough_input hb hu (pa rfl) hr hs ht
    exact ⟨⟨hb,hu,fun _ => ⟨pa rfl,u⟩⟩,n⟩
  | up =>
    have w := (param_bounds hb hu).2.2.2.1
    change s ∈ Icc (0:ℝ) 1.4 at hs
    change t ∈ Icc (0:ℝ) 1 at ht
    have v : 0 ≤ 1/8+shiftQ b := by linarith only [w.1]
    refine ⟨⟨hb,hu,by simp⟩,(pi_norm_le_iff_of_nonneg (by norm_num)).mpr ?_⟩
    intro i
    rw [Real.norm_eq_abs]
    fin_cases i
    · exact abs_le.mpr ⟨by change -1.4 ≤ r; linarith [hr.1],by change r ≤ 1.4; linarith [hr.2]⟩
    · norm_num [input]
    · change |s| ≤ 1.4
      rw [abs_of_nonneg hs.1]; linarith [hs.2]
    · change |(1/8+shiftQ b)*t| ≤ 1.4
      rw [abs_of_nonneg (mul_nonneg v ht.1)]
      exact (mul_le_of_le_one_right v ht.2).trans (by linarith only [w.2])
end
end AGlob.Entry
#print axioms AGlob.Entry.kept_input
