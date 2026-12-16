import Hurwitz
/- Equilibrium and threshold calculations adapted from the part (a) formalization by rdrd111. -/
namespace AGlob
set_option maxHeartbeats 1500000

theorem lw_mono {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : lw a ≤ lw b :=
  add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h
    (mul_pos gg_pos (add_pos zero_lt_one kk_pos)).le)) (mul_le_mul h h ha (ha.trans h))
theorem nw_anti {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    nw b < nw a := by
  have hp := mul_pos ff_pos mm_pos
  have ha1 := hab.trans_le hb
  have h1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (mul_le_mul_of_nonneg_left hab.le dd_pos.le) gg)
      hp.le) (sub_nonneg.mpr hb)
  have he := mul_pos hp (gd_pos ha1.le)
  have h2 := mul_lt_mul_of_pos_left (sub_lt_sub_left hab 1) he
  exact lt_of_lt_of_le (div_lt_div_of_pos_right (lt_of_le_of_lt h1 h2) (lw_pos (ha.trans hab.le)))
    (div_le_div_of_nonneg_left (mul_pos he (sub_pos.mpr ha1)).le (lw_pos ha) (lw_mono ha hab.le))
theorem nw_zero : nw 0 = ff := by
  have hm := mm_pos.ne'
  have hg := gg_pos.ne'
  simp [nw,lw]
  field_simp
theorem nw_one : nw 1 = 0 := by simp [nw]
theorem nw_lt {b : ℝ} (hb : 0 < b) (h : b ≤ 1) : nw b < ff :=
  (nw_anti le_rfl hb h).trans_eq nw_zero
theorem yb_nn {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) : 0 ≤ yb b := by
  unfold yb
  apply sub_nonneg.mpr
  simpa using (inv_le_inv₀ zero_lt_one hb).mpr hb'
theorem yb_anti {a b : ℝ} (ha : 0 < a) (hab : a < b) : yb b < yb a :=
  sub_lt_sub_right ((inv_lt_inv₀ (ha.trans hab) ha).mpr hab) _
theorem y_zero {b : ℝ} (hb : 0 < b) :
    yRH (yb b) = 0 ↔ rh (pw b) (qw b) = 0 := by
  rw [yRH_id hb, mul_eq_zero]
  have h : (lw b/b^2)^6 ≠ 0 := pow_ne_zero 6 (div_ne_zero (lw_pos hb.le).ne' (pow_ne_zero 2 hb.ne'))
  exact or_iff_right h
theorem rh_order {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1)
    (he : rh (pw a) (qw a) = 0) : rh (pw b) (qw b) ≠ 0 := by
  have h := y_lt (yb_nn (ha.trans hab) hb) (yb_anti ha hab)
  rw [(y_zero ha).mpr he] at h
  exact fun e => h.ne ((y_zero (ha.trans hab)).mpr e)
theorem n0_box {B : ℝ} (h : blo ≤ B) (k : B ≤ bhi) :
    819194611143281390411/1000000000000000000000000 < nw B ∧
    nw B < 819194611143281390412/1000000000000000000000000 := by
  have a : 0 < blo := by norm_num [blo]
  have b : bhi ≤ 1 := by norm_num [bhi]
  have f {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) : nw y ≤ nw x := by
    rcases hxy.eq_or_lt with rfl|hs
    · exact le_rfl
    · exact (nw_anti hx hs hy).le
  constructor
  · apply lt_of_lt_of_le _ (f (a.le.trans h) k b)
    norm_num [nw,bhi,lw,mm,kk,gg,ff,dd,ee]
  · apply lt_of_le_of_lt (f a.le h (k.trans b))
    norm_num [nw,blo,lw,mm,kk,gg,ff,dd,ee]
end AGlob
namespace AGlob
set_option maxHeartbeats 3000000
open Set

theorem y_cont : Continuous yRH := by
  have E : yRH = yPoly := funext y_id
  rw [E]
  unfold yPoly
  fun_prop

theorem nw_cover {N : ℝ} (hN : 0 < N) (hn : N < ff) :
    ∃ b, 0 < b ∧ b < 1 ∧ nw b = N := by
  have hc : ContinuousOn nw (Icc 0 1) := by
    change ContinuousOn ((fun b => ff*mm*(gg-dd*b)*(1-b)) / lw) (Icc 0 1)
    apply ContinuousOn.div
    · fun_prop
    · unfold lw
      fun_prop
    · exact fun b h => (lw_pos h.1).ne'
  obtain ⟨b,hb,h⟩ := intermediate_value_Icc' zero_le_one hc
    (show N ∈ Icc (nw 1) (nw 0) by rw [nw_one,nw_zero]; exact ⟨hN.le,hn.le⟩)
  refine ⟨b,lt_of_le_of_ne hb.1 ?_,lt_of_le_of_ne hb.2 ?_,h⟩
  · intro e
    rw [← e,nw_zero] at h
    exact hn.ne h.symm
  · intro e
    rw [e,nw_one] at h
    exact hN.ne h

theorem nw_comparison {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (h : nw b ≥ nw a) : b ≤ a :=
  le_of_not_gt (fun e => (nw_anti ha e hb).not_ge h)
end AGlob
namespace AGlob
open Bio.oncolytic_virotherapy_abernathy_conjecture
set_option maxHeartbeats 1500000

theorem flow_unique {b : ℝ} (hb : 0 < b) (hu : b < 1)
    {x : Pt} (hx : 0 < x 0) (hy : 0 < x 1) (he : flow b x = 0) : x = unit4 := by
  have g : x 0 * gain b x = 0 := congrFun he 0
  have i : fy b x = 0 := congrFun he 1
  have j : ee*(x 1-x 2) = 0 := congrFun he 2
  have k : ff*(x 1-x 3) = 0 := congrFun he 3
  have e := (mul_eq_zero.mp g).resolve_left hx.ne'
  have r := (sub_eq_zero.mp ((mul_eq_zero.mp j).resolve_left ee_pos.ne')).symm
  have s := (sub_eq_zero.mp ((mul_eq_zero.mp k).resolve_left ff_pos.ne')).symm
  unfold gain ell kon at e
  unfold fy at i
  rw [r,s] at e i
  have hd := add_pos dd_pos (qw_pos hb hu.le)
  have f := sub_pos.mpr hu
  have hq := qw_pos hb hu.le
  have a : 0 < (dd+qw b)*(1-b+b*x 1)*qw b*(1+kk+mm)+
      pw b*((dd+qw b)*(1-b)+qw b*x 1) :=
    add_pos (mul_pos (mul_pos (mul_pos hd (add_pos f (mul_pos hb hy))) hq)
      (add_pos (add_pos zero_lt_one kk_pos) mm_pos))
      (mul_pos (pw_pos hb) (add_pos (mul_pos hd f) (mul_pos hq hy)))
  have y : x 1 = 1 := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show ((dd+qw b)*(1-b+b*x 1)*qw b*(1+kk+mm)+
        pw b*((dd+qw b)*(1-b)+qw b*x 1))*(x 1-1) = 0 by
      linear_combination -((dd+qw b)*(1-b+b*x 1))*e - pw b*i)).resolve_left a.ne'
  have z : x 0 = 1 := by
    rw [y] at e
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show pw b*(x 0-1) = 0 by linear_combination -e)).resolve_left
      (pw_pos hb).ne'
  funext l
  fin_cases l
  · exact z
  · exact y
  · exact r.trans y
  · exact s.trans y

theorem eq_unique {b : ℝ} (hb : 0 < b) (hu : b < 1)
    {P : Pt} (he : IsPosEquilibrium (nw b) P) : P = eq4 b := by
  have hp := physical_norm hb hu.le P
  have k : flow b (normX b P) = 0 := by
    funext j
    have e := scale_field hb (normX b P) j
    rw [hp,he.2] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (scale_pos hb hu.le j).ne'
  have a : 0 < normX b P 0 :=
    div_pos (sub_pos.mpr (he.1 0)) (scale_pos hb hu.le 0)
  have d : 0 < normX b P 1 :=
    div_pos (sub_pos.mpr (he.1 1)) (scale_pos hb hu.le 1)
  rw [flow_unique hb hu a d k] at hp
  exact hp.symm
end AGlob
namespace AGlob
open Bio.oncolytic_virotherapy_abernathy_conjecture
set_option maxHeartbeats 3000000

theorem same_hur {a b f d u v z r : ℝ} (h : a = u) (k : b = v) (l : f = z) (m : d = r) :
    a*b*f-(f^2+a^2*d) = u*v*z-(z^2+u^2*r) := by rw [h,k,l,m]
theorem rh_transfer {p q v : ℝ} (h : p*v = kk*q*(dd+q)) :
    RH4 (-p) (-p) (-p) (-p) v (-(dd+q)) (-(kk*q)) p c (-ee) (ff*gg) (-ff) =
      rh p q := by
  unfold RH4 rh
  apply same_hur
  · unfold ca e3; ring
  · unfold cb e3 e2
    linear_combination h + q*ck
  · unfold cc e2 e1 mm
    linear_combination (ee+ff+c+ff*gg)*h + (p*q+q*ff+q*(dd+q))*ck
  · unfold cd e1 mm
    linear_combination (ee*ff+c*ff+ee*ff*gg)*h + (p*q*ff+q*(dd+q)*ff)*ck

theorem eq_rh {b : ℝ} (hb : 0 < b) : routhHurwitz (eq4 b) = rh (pw b) (qw b) := by
  have a : U (eq4 b) = pw b := by simp [U,eq4,physical,scaleX,unit4,offsetX]
  have i : I (eq4 b) = kk*qw b := by simp [I,eq4,physical,scaleX,unit4,offsetX]
  have e : E (eq4 b) = qw b := by simp [E,eq4,physical,scaleX,unit4,offsetX]
  have v : V (eq4 b) = mm*qw b + nw b/ff := by simp [V,eq4,physical,scaleX,unit4,offsetX]
  have hv : pw b * V (eq4 b) = kk*qw b*(dd+qw b) := by
    rw [v,mul_add,pmq hb,pshift hb]
    ring
  have j : 1-I (eq4 b)-2*U (eq4 b)-V (eq4 b)-E (eq4 b) = -pw b := by
    rw [a,i,v,e]
    have k := ell_n hb.le
    unfold ell at k
    linarith only [k]
  rw [routhHurwitz_eq,j,a,i,e,ak]
  have d0 : -γ*qw b-δ_I = -(dd+qw b) := by change -1*qw b-dd = _; ring
  have d1 : -γ*(kk*qw b) = -(kk*qw b) := by rw [γ,neg_one_mul]
  rw [d0,d1]
  exact rh_transfer hv

theorem threshold_of_root {B : ℝ} (bp : 0 < B) (bu : B < 1)
    (he : rh (pw B) (qw B) = 0) : IsHopfThreshold (nw B) := by
  refine ⟨nw_pos bp.le bu,nw_lt bp bu.le,⟨_,eq_pos bp bu,(eq_rh bp).trans he⟩,?_⟩
  intro N hn hN P hp
  obtain ⟨b,hb,hu,rfl⟩ := nw_cover hn (hN.trans (nw_lt bp bu.le))
  have hl : B < b := not_le.mp (fun hle => by
    rcases hle.eq_or_lt with h'|h'
    · exact hN.ne (congrArg nw h')
    · exact (nw_anti hb.le h' bu.le).not_ge hN.le)
  rw [eq_unique hb hu hp,eq_rh hb]
  exact rh_order bp hl hu.le he

theorem cutoff : ∃ N₀ : ℝ, IsHopfThreshold N₀ ∧
    0.000819194611143281390411 < N₀ ∧ N₀ < 0.000819194611143281390412 := by
  have ha : 0 < blo := by norm_num [blo]
  have e : blo ≤ bhi := by norm_num [blo,bhi]
  have hy : ContinuousOn yb (Set.Icc blo bhi) :=
    (continuousOn_id.inv₀ (fun _ hx => (lt_of_lt_of_le ha hx.1).ne')).sub continuousOn_const
  have ht : ContinuousOn (fun b => yRH (yb b)) (Set.Icc blo bhi) := y_cont.comp_continuousOn hy
  obtain ⟨B,hB,hz⟩ := intermediate_value_Icc' e ht
    (show (0:ℝ) ∈ Set.Icc (yRH (yb bhi)) (yRH (yb blo)) from ⟨yhi_sign.le,ylo_sign.le⟩)
  have bp := ha.trans_le hB.1
  have bu := hB.2.trans_lt (show bhi < 1 by norm_num [bhi])
  have he := (y_zero bp).mp hz
  obtain ⟨l,u⟩ := n0_box hB.1 hB.2
  exact ⟨nw B,threshold_of_root bp bu he,by linarith only [l],by linarith only [u]⟩

theorem threshold_unique {M N : ℝ} (h : IsHopfThreshold M) (k : IsHopfThreshold N) : M = N := by
  obtain ⟨P,hP,hp⟩ := h.2.2.1
  obtain ⟨Q,hQ,hq⟩ := k.2.2.1
  exact le_antisymm (le_of_not_gt (fun e => h.2.2.2 N k.1 e Q hQ hq))
    (le_of_not_gt (fun e => k.2.2.2 M h.1 e P hP hp))

theorem overlap : 0.00081641545 < nw 0.87899 ∧ nw 0.87899 < 0.00081641546 := by
  norm_num [nw,lw,mm,kk,gg,ff,dd,ee]

theorem wide_parameters {N : ℝ} (hn : 0 < N) (hi : N ≤ nw 0.87899) :
    ∃ b ∈ Set.Ico (0.87899:ℝ) 1, nw b = N := by
  obtain ⟨b,p,u,rfl⟩ := nw_cover hn (hi.trans_lt (nw_lt (by norm_num) (by norm_num)))
  exact ⟨b,⟨nw_comparison p.le (by norm_num) hi,u⟩,rfl⟩
end AGlob
#print axioms AGlob.eq_unique
#print axioms AGlob.cutoff
#print axioms AGlob.threshold_unique
#print axioms AGlob.overlap
#print axioms AGlob.wide_parameters
