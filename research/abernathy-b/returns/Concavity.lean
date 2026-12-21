import Shape
namespace AGlob.Entry
open Filter Set Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- A slightly enlarged domain containing every central and progress box. -/
def peakDomain (p : Section) : Prop :=
  p.1 ∈ Ioc (0:ℝ) 7.25 ∧ |p.2.1| ≤ 0.003 ∧ |p.2.2| ≤ 0.001

private theorem peak_sign {b A s j : ℝ} (hb : 0.87899 ≤ b) (hu : b < 1)
    (ha : A ∈ Ioc (0:ℝ) 7.25) (hs : s ∈ Icc (0.45:ℝ) 0.75)
    (hj : j ∈ Icc (0:ℝ) 0.034) :
    let x := peakState b A s j
    (∀ i, 0 < x i) ∧ event b x = 0 ∧ acceleration b x < 0 := by
  let Y := qw b + A
  let Z := qw b + A*(1-s)
  let L := vR b + A
  let W := vR b + A*(1-j*L)
  let X := (dd+Z)*Y/(gg*W)
  have bp : 0 < b := by linarith
  obtain ⟨_,q,v,h,eq⟩ := param_bounds hb hu
  have ap := ha.1
  have yp : 0 < Y := add_pos_of_nonneg_of_pos q.1 ap
  have zp : 0 < Z := add_pos_of_nonneg_of_pos q.1
    (mul_pos ap (by linarith only [hs.2]))
  have lp : 0 < L := add_pos_of_nonneg_of_pos v.1 ap
  have ll : L ≤ 9.25 := by unfold L; linarith only [v.2,ha.2]
  have jl := mul_le_mul hj.2 ll lp.le (by norm_num)
  have wv : vR b < W := lt_add_of_pos_right _ (mul_pos ap (by linarith only [jl]))
  have wp := v.1.trans_lt wv
  have gw := mul_pos gg_pos wp
  have dy := mul_pos (add_pos dd_pos zp) yp
  have xp : 0 < X := div_pos dy gw
  have stationary : gg*W*X = (dd+Z)*Y := mul_div_cancel₀ _ gw.ne'
  have eqw : W = L*(1-A*j) := by unfold W L; ring
  have bar : qw b/b = vR b := by unfold qw vR; field_simp
  have vq : b*vR b = qw b := by rw [← bar,mul_div_cancel₀ _ bp.ne']
  have wpq : pw b ≤ X := by
    have low : b*W ≤ Y := by
      have u : W ≤ L := by
        rw [eqw]
        exact mul_le_of_le_one_right lp.le (sub_le_self _ (mul_nonneg ap.le hj.1))
      apply (mul_le_mul_of_nonneg_left u bp.le).trans
      unfold L Y
      rw [mul_add,vq]
      linarith only [mul_le_of_le_one_left ap.le hu.le]
    have zq : qw b ≤ Z := le_add_of_nonneg_right
      (mul_nonneg ap.le (by linarith only [hs.2]))
    apply (mul_le_mul_iff_right₀ gw).mp
    rw [stationary,show gg*W*pw b = (dd+qw b)*(b*W) by
      rw [mul_right_comm,pq_rel bp.le]; ring]
    exact mul_le_mul (add_le_add_right zq _) low (mul_pos bp wp).le (add_pos dd_pos zp).le
  have cap : 1-X-(kk*Y+Z+mm*W) ≤ -(1-s)*A := by
    have balance := pqi_sum bp
    rw [bar] at balance
    have k := mul_pos kk_pos ap
    have m := mul_le_mul_of_nonneg_left wv.le mm_pos.le
    unfold Y Z
    linarith only [k,m,wpq,balance]
  have delta : Y-W+shiftQ b = L*(A*j) := by
    rw [eqw]
    unfold L Y
    rw [eq]; ring
  have fd : ff*(Y-W+shiftQ b) < W*(0.34*A) := by
    have ratio : ff*j < (1-A*j)*0.34 := by
      have a1 := mul_le_mul ha.2 hj.2 hj.1 (by norm_num)
      have a2 := mul_le_mul (show ff ≤ 7.42 by norm_num [ff]) hj.2 hj.1 (by norm_num)
      linarith only [a1,a2]
    rw [delta,eqw]
    linarith only [mul_lt_mul_of_pos_left ratio (mul_pos lp ap)]
  have zmax : dd + Z ≤ 9 := by
    have u := mul_le_mul ha.2 (show 1-s ≤ 0.55 by linarith only [hs.1])
      (by linarith only [hs.2]) (by norm_num)
    unfold Z
    linarith only [u,q.2,show dd ≤ 3.23 by norm_num [dd]]
  have margin : (dd+Z)*(-(1-s)+0.34) ≤ ee*s := by
    have e : -(1-s)+0.34 ≤ 0.12*s := by linarith only [hs.2]
    apply (mul_le_mul_of_nonneg_left e (add_pos dd_pos zp).le).trans
    have c : (dd+Z)*0.12 ≤ ee := by linarith only [zmax,show 1.12 ≤ ee by norm_num [ee]]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right c (by linarith only [hs.1])
  have control : gg*(W*(X*(1-X-(kk*Y+Z+mm*W))) + X*(ff*(Y-W+shiftQ b))) <
      gg*W*X*((-(1-s)+0.34)*A) := by
    linarith only [mul_le_mul_of_nonneg_left cap (mul_pos gw xp).le,
      mul_lt_mul_of_pos_left fd (mul_pos gg_pos xp)]
  rw [stationary] at control
  change (∀ i, 0 < (![X,Y,Z,W] : Pt) i) ∧ gg*W*X-(dd+Z)*Y = 0 ∧
    gg*(W*(X*(1-X-(kk*Y+Z+mm*W)))+X*(ff*(Y-W+shiftQ b))) -
      (dd+Z)*(gg*W*X-(dd+Z)*Y) - Y*(ee*(Y-Z)) < 0
  refine ⟨?_,by rw [stationary,sub_self],?_⟩
  · intro i
    fin_cases i
    · exact xp
    · exact yp
    · exact zp
    · exact wp
  · have dif : Y-Z = A*s := by unfold Y Z; ring
    rw [stationary,sub_self,dif]
    linarith only [control,mul_le_mul_of_nonneg_left margin (mul_pos yp ap).le]

theorem peak_domain_sign {b : ℝ} {p : Section} (hb : 0.87899 ≤ b) (hu : b < 1)
    (h : peakDomain p) :
    (∀ i, 0 < embedPeak b p i) ∧ event b (embedPeak b p) = 0 ∧
      acceleration b (embedPeak b p) < 0 := by
  obtain ⟨ha,s,j⟩ := h
  obtain ⟨cs,cj⟩ := Shape.profile_bounds hb hu ha
  apply peak_sign hb hu ha
  · constructor <;> linarith only [cs.1,cs.2,(abs_le.mp s).1,(abs_le.mp s).2]
  · constructor <;> linarith only [cj.1,cj.2,(abs_le.mp j).1,(abs_le.mp j).2]
end
end AGlob.Entry
#print axioms AGlob.Entry.peak_domain_sign
